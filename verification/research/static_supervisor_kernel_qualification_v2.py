"""Real-kernel static fixture observations; inaccessible kernels are NOT_EXECUTED.

No mocked cgroup can produce a passing control. Even twelve observed controls
cover only the bounded static candidate, not broader I05/provider admission.
"""
from __future__ import annotations
import argparse
from dataclasses import asdict
from hashlib import sha256
import json
import os
from pathlib import Path
import select
import signal
import subprocess
import sys
import time

ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT))
sys.path.insert(0,str(ROOT/'apps/permansson/application-successor/src'))
from permansson_app.errors import AppError
from permansson_app.federation.aggregate_budget_v2 import AggregateLimits
from permansson_app.federation.platform_contract_v2 import REQUIRED_KERNEL_CONTROLS, inspect_platform
from permansson_app.federation.worker_supervisor_v2 import CgroupBudgetDomain, ReceiverProgram
from permansson_app.federation.static_supervisor_candidate_v2 import AUTHORITY, ROLES, UID_LOCK_ROOT, StaticSupervisorCandidate

OK=sha256(b'OK\n').hexdigest()
C_SOURCE=ROOT/'verification/research/fixtures/static_supervisor_probe_v2.c'
CPU_LIMIT_US=300_000
OUTPUT_LIMIT_BYTES=1024


def require(value,message):
    if not value: raise ValueError(message)


def preflight(delegation,runtime):
    observed=inspect_platform(); reasons=[]
    if observed['system']!='Linux' or observed['machine']!='x86_64':reasons.append('LINUX_X86_64_REQUIRED')
    if observed['euid']!=0:reasons.append('PRIVILEGED_RECEIVER_NOT_AVAILABLE')
    if not observed['cgroup2_mounted']:reasons.append('REAL_CGROUP2_MOUNT_UNAVAILABLE')
    if not {'cpu','memory','pids'}<=set(observed['controllers_observed']):reasons.append('REQUIRED_CONTROLLERS_UNAVAILABLE')
    if observed['euid']==0:
        caps=next((line.split()[1] for line in Path('/proc/self/status').read_text().splitlines() if line.startswith('CapEff:')),'0')
        if any(not int(caps,16)&(1<<bit) for bit in (6,7,8,18,21)):reasons.append('REQUIRED_PRIVILEGED_SETUP_CAPABILITIES_UNAVAILABLE')
        for path,kind in ((delegation,'cgroup'),(runtime,'runtime'),(UID_LOCK_ROOT,'uid_registry')):
            fd=None
            try:
                require(path.absolute()==path.resolve(),'linked receiver directory')
                fd=CgroupBudgetDomain._open_sealed_directory(path.absolute())
                if kind=='cgroup':
                    CgroupBudgetDomain._require_cgroup2(fd)
                    require({'cpu','memory','pids'}<=set(CgroupBudgetDomain._read_at(fd,'cgroup.subtree_control').split()),'controllers are not predelegated')
                    require(not CgroupBudgetDomain._read_at(fd,'cgroup.procs').strip(),'delegation has internal tasks')
            except (OSError,AppError,ValueError) as exc:reasons.append(kind.upper()+'_PREFLIGHT_REJECTED:'+str(exc)[:300])
            finally:
                if fd is not None:os.close(fd)
    return {'eligible_for_explicit_static_probe':not reasons,'reasons':reasons,'platform':observed}


def selected_program(args):
    require(args.probe is not None and args.probe_sha256 is not None,'preprovisioned static probe and expected SHA-256 are required')
    return ReceiverProgram('static.kernel.fixture.v2',args.probe.absolute(),args.probe_sha256)


def supervisor(args,**limits):
    return StaticSupervisorCandidate(args.delegation,args.runtime_parent,worker_uid=args.worker_uid,
        worker_gid=args.worker_uid,limits=AggregateLimits(**limits))


def attempt(run,program,mode,*arguments,role='producer',input_bytes=b'',cancellation_fd=None):
    return run.attempt(role,program,(mode,*arguments),input_bytes=input_bytes,
                       expected_artifact_sha256=OK,cancellation_fd=cancellation_fd)


def closed_observation(run):
    error=None
    try: run.close()
    except (AppError,OSError) as exc:error={'type':type(exc).__name__,'message':str(exc)}
    return error


def ordinary_case(args,name):
    program=selected_program(args)
    limits={'wall_ns':10_000_000_000,'memory_bytes':96*1024**2,'pids':8}
    if name in ('joint_cpu_usage_exceeds_single_run_budget','failed_attempt_usage_remains_charged'):limits['cpu_us']=CPU_LIMIT_US
    if name=='combined_stream_and_artifact_output_exhaustion':limits['output_bytes']=OUTPUT_LIMIT_BYTES
    run=supervisor(args,**limits); failure=None; result=None; details={}
    try:
        if name=='joint_cpu_usage_exceeds_single_run_budget':result=attempt(run,program,'joint-cpu')
        elif name=='joint_memory_peak_exceeds_single_run_budget':result=attempt(run,program,'joint-memory')
        elif name=='descendant_survives_leader_exit_is_killed':result=attempt(run,program,'orphan')
        elif name=='worker_cannot_move_out_of_cgroup':result=attempt(run,program,'migration',str(args.delegation/'cgroup.procs'))
        elif name=='worker_cannot_reset_accounting_or_limits':
            for target in ('memory.peak','cpu.max','pids.max'):
                result=attempt(run,program,'reset',str(run.domain.path/target),role=ROLES[len(run.results)])
                require(result['status']=='LITERAL_OBSERVED_PASS','worker reset protection probe failed')
        elif name=='fork_expansion_hits_pids_max':result=attempt(run,program,'pids')
        elif name=='failed_attempt_usage_remains_charged':
            first=attempt(run,program,'failcpu','0.20')
            require(first['status']=='EXECUTION_FAILURE','first retry fixture did not fail')
            details['after_failed_attempt']=run.domain.ledger.snapshot()
            result=attempt(run,program,'cpu','0.20')
        elif name=='combined_stream_and_artifact_output_exhaustion':result=attempt(run,program,'output')
        elif name=='no_network_or_source_fetch_during_execution':
            result=attempt(run,program,'network-source',str(C_SOURCE))
            require(result['status']=='LITERAL_OBSERVED_PASS','network/source access probe failed')
            # Input is a valid executable, but fd0 must remain non-executable.
            result=attempt(run,program,'input-exec',role='provider',input_bytes=args.probe.read_bytes())
        elif name=='atomic_publication_only_after_quiescent_success':
            target=args.runtime_parent/('published-'+run.domain.run_id)
            for role in ROLES:
                require(not target.exists(),'artifact published before complete success')
                result=attempt(run,program,'ok',role=role)
                require(result['status']=='LITERAL_OBSERVED_PASS','literal fixture stage failed')
            details['publication']=run.publish(args.runtime_parent,target.name)
            require((target/'artifact.bin').read_bytes()==b'OK\n','published artifact differs')
            require((target/'report.json').is_file(),'atomic publication lacks report')
            details['published_path']=str(target)
        else:raise ValueError('unknown ordinary control')
    except AppError as exc:failure={'code':exc.code,'message':str(exc)}
    finally:
        snapshot=run.domain.ledger.snapshot()
        if not run.closed:
            raw=asdict(run.domain.observe())
            cleanup=closed_observation(run)
        else:raw={'populated':False,'pids_current':0};cleanup=None
    row={'status':'OBSERVED_PASS_STATIC_SCOPE_ONLY','result':result,'failure':failure,'accounting':snapshot,
         'kernel_after_cleanup':raw,'cleanup_error':cleanup,'details':details,**AUTHORITY}
    check_ordinary_observation(name,row)
    return row


def check_ordinary_observation(name,row):
    """Apply the same per-control predicates at capture and receiver intake."""
    raw,snapshot,details=row['kernel_after_cleanup'],row['accounting'],row['details']
    failure,result=row['failure'],row['result']
    def counter(value):
        require(type(value) is int and value>=0,'invalid observation counter')
        return value
    require(raw['populated'] is False and counter(raw['pids_current'])==0,'kernel domain still populated')
    require(row['cleanup_error'] is None,'cleanup guard failed')
    negatives={'joint_cpu_usage_exceeds_single_run_budget','joint_memory_peak_exceeds_single_run_budget',
               'fork_expansion_hits_pids_max','failed_attempt_usage_remains_charged','combined_stream_and_artifact_output_exhaustion'}
    if name in negatives:
        require(failure is not None and failure['code']=='AGGREGATE_EXHAUSTED','actual resource exhaustion was not observed')
        if name in ('joint_cpu_usage_exceeds_single_run_budget','failed_attempt_usage_remains_charged'):
            require(counter(raw['cpu_us'])>CPU_LIMIT_US,'cumulative CPU did not exceed the one-run ceiling')
        if name=='joint_memory_peak_exceeds_single_run_budget':require(max(counter(raw['memory_max_events']),counter(raw['oom_events']))>0,'no kernel memory event')
        if name=='fork_expansion_hits_pids_max':require(counter(raw['pids_max_events'])>0,'no real kernel pids event')
        if name=='combined_stream_and_artifact_output_exhaustion':require(counter(snapshot['output_bytes'])>OUTPUT_LIMIT_BYTES,'combined output did not exhaust')
        if name=='failed_attempt_usage_remains_charged':
            require(counter(snapshot['attempts'][1]['cpu_start_us'])>=counter(details['after_failed_attempt']['cpu_us'])>0,'failed CPU charge reset')
    elif name=='descendant_survives_leader_exit_is_killed':
        require(failure is None and result['reason']=='DESCENDANTS_AFTER_LEADER_EXIT','no actual surviving descendant was detected')
    else:
        require(failure is None and result['status']=='LITERAL_OBSERVED_PASS','literal protection control failed')
        if name=='atomic_publication_only_after_quiescent_success':
            publication=details['publication']
            require(publication['accounting']==snapshot and tuple(x['role'] for x in publication['attempts'])==ROLES and
                    all(x['status']=='LITERAL_OBSERVED_PASS' for x in publication['attempts']) and
                    publication['attempts'][-1]==result and Path(details['published_path']).name=='published-'+snapshot['run_id'],
                    'incomplete atomic publication')


def lifecycle_child(args):
    run=supervisor(args,wall_ns=2_000_000_000,memory_bytes=96*1024**2,pids=8)
    print(json.dumps({'cgroup':str(run.domain.path),'runtime':str(run.root),'watchdog_pid':run.watchdog_pid}),flush=True)
    failure=None
    try:attempt(run,selected_program(args),'sleep-descendants',cancellation_fd=args.cancel_fd)
    except AppError as exc:failure=exc.code
    finally:
        raw=asdict(run.domain.observe());closed_observation(run)
    print(json.dumps({'failure':failure,'kernel':raw}),flush=True)


def lifecycle_case(args,name):
    read_fd,write_fd=os.pipe2(os.O_CLOEXEC)
    command=[sys.executable,'-B',__file__,'--run','--child-case',name,'--delegation',str(args.delegation),
             '--runtime-parent',str(args.runtime_parent),'--probe',str(args.probe),'--probe-sha256',args.probe_sha256,
             '--worker-uid',str(args.worker_uid),'--output',str(args.output), '--cancel-fd',str(read_fd)]
    proc=subprocess.Popen(command,stdout=subprocess.PIPE,stderr=subprocess.PIPE,pass_fds=(read_fd,),start_new_session=True)
    os.close(read_fd);ready=None
    try:
        require(select.select([proc.stdout],[],[],8)[0],'receiver readiness timeout')
        ready=json.loads(proc.stdout.readline(8192));path=Path(ready['cgroup'])
        require(path.parent==args.delegation and path.name.startswith('permansson-'),'unexpected receiver cgroup')
        deadline=time.monotonic()+3
        while time.monotonic()<deadline:
            if len((path/'cgroup.procs').read_text().split())>=3:break
            require(proc.poll() is None,'fixture failed before descendants started');time.sleep(0.005)
        else:raise ValueError('actual descendants were never observed')
        if name=='cancellation_kills_all_descendants':os.write(write_fd,b'C')
        elif name=='supervisor_death_kills_all_descendants':proc.kill()
        else:os.kill(proc.pid,signal.SIGSTOP)  # supplemental stopped-supervisor wall test
        deadline=time.monotonic()+6
        while time.monotonic()<deadline:
            if not path.exists() or ('populated 0' in (path/'cgroup.events').read_text().splitlines() and
                (name=='stopped_supervisor_wall_budget' or (path/'pids.current').read_text().strip()=='0')):break
            time.sleep(0.01)
        else:raise ValueError('watchdog/cancellation left descendants alive')
        if name=='stopped_supervisor_wall_budget':os.kill(proc.pid,signal.SIGCONT)
        stdout,stderr=proc.communicate(timeout=8)
        require(not path.exists() or (path/'pids.current').read_text().strip()=='0',
                'zombie PID charges remain after receiver/host reaping')
        if name=='cancellation_kills_all_descendants':
            value=json.loads(stdout);require(value['failure']=='STATIC_CANCELLED','cancellation did not produce explicit failure')
        if name=='supervisor_death_kills_all_descendants':require(proc.returncode==-signal.SIGKILL,'supervisor was not killed')
        if name=='stopped_supervisor_wall_budget':
            value=json.loads(stdout);require(value['failure']=='AGGREGATE_EXHAUSTED','stalled supervisor did not observe watchdog exhaustion')
        return {'status':'OBSERVED_PASS_STATIC_SCOPE_ONLY','ready':ready,'receiver_exit_code':proc.returncode,
                'receiver_stdout':stdout.decode()[:8192],'receiver_stderr':stderr.decode()[:8192],**AUTHORITY}
    finally:
        os.close(write_fd)
        if proc.poll() is None:
            try:os.kill(proc.pid,signal.SIGCONT)
            except ProcessLookupError:pass
            proc.kill();proc.communicate(timeout=8)
        if ready:
            path=Path(ready['cgroup'])
            # Explicit trusted harness cleanup, never a worker/provider path.
            if path.parent==args.delegation and path.exists():
                fd=CgroupBudgetDomain._open_sealed_directory(path)
                try:
                    CgroupBudgetDomain._require_cgroup2(fd)
                    kill=os.open('cgroup.kill',os.O_WRONLY|os.O_CLOEXEC,dir_fd=fd)
                    try:os.write(kill,b'1\n')
                    finally:os.close(kill)
                finally:os.close(fd)
                if (path/'pids.current').read_text().strip()=='0':path.rmdir()
            runtime=Path(ready['runtime'])
            if runtime.parent==args.runtime_parent and runtime.name.startswith('run-') and runtime.is_dir():runtime.rmdir()


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--delegation',type=Path,default=Path('/sys/fs/cgroup/permansson-receiver'))
    parser.add_argument('--runtime-parent',type=Path,default=Path('/var/lib/permansson/static-qualification'))
    parser.add_argument('--probe',type=Path);parser.add_argument('--probe-sha256')
    parser.add_argument('--worker-uid',type=int,default=65536)
    parser.add_argument('--output',type=Path,required=True);parser.add_argument('--run',action='store_true')
    parser.add_argument('--child-case');parser.add_argument('--cancel-fd',type=int)
    args=parser.parse_args()
    if args.child_case:
        require(args.run and args.child_case in (*REQUIRED_KERNEL_CONTROLS,'stopped_supervisor_wall_budget'),'unregistered lifecycle child')
        lifecycle_child(args);return
    require(not args.output.exists(),'output already exists')
    observed=preflight(args.delegation,args.runtime_parent)
    report={'format':'Permansson.StaticKernelCandidateObservation.v2','status':'BLOCKED_KERNEL_QUALIFICATION',
            'scope':'STATIC_WORKER_DESCENDANTS_WITH_BOUNDED_RECEIVER_OVERHEAD_NOT_FULL_I05',
            'preflight':observed,'fixture_source_sha256':sha256(C_SOURCE.read_bytes()).hexdigest(),
            'controls':{name:{'status':'NOT_EXECUTED'} for name in REQUIRED_KERNEL_CONTROLS},
            'supplemental':{'stopped_supervisor_wall_budget':{'status':'NOT_EXECUTED'}},
            'broader_I05_gate':'BLOCKED_OUTER_RECEIVER_AND_DYNAMIC_PROVIDER_SCOPE',**AUTHORITY}
    def save():args.output.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
    save()
    if not observed['eligible_for_explicit_static_probe'] or not args.run:
        if observed['eligible_for_explicit_static_probe']:report['status']='PREFLIGHT_ONLY_NOT_EXECUTED'
        save();print(json.dumps({'status':report['status'],'executed_controls':0,**AUTHORITY}));return
    selected_program(args)
    from verification.research.xcomp.backend_review_v2 import context
    report['execution_context'] = context(args, args.probe_sha256)
    for name in (*REQUIRED_KERNEL_CONTROLS,'stopped_supervisor_wall_budget'):
        try:
            value=lifecycle_case(args,name) if name in ('cancellation_kills_all_descendants','supervisor_death_kills_all_descendants','stopped_supervisor_wall_budget') else ordinary_case(args,name)
        except Exception as exc:value={'status':'FAIL','exception_type':type(exc).__name__,'message':str(exc)[:3000]}
        report['controls' if name in REQUIRED_KERNEL_CONTROLS else 'supplemental'][name]=value;save()
    passed=all(row['status']=='OBSERVED_PASS_STATIC_SCOPE_ONLY' for group in ('controls','supplemental') for row in report[group].values())
    require(report['execution_context'] == context(args, args.probe_sha256), 'static observation context changed')
    report['status']='LOCAL_STATIC_KERNEL_CONTROLS_OBSERVED_REVIEW_REQUIRED' if passed else 'STATIC_KERNEL_CONTROLS_FAILED'
    save();print(json.dumps({'status':report['status'],**AUTHORITY}))


if __name__=='__main__':main()
