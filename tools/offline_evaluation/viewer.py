"""Render a self-contained, read-only view of the verified reference receipts."""
import base64
import hashlib
import json
from pathlib import Path

from evaluate import check


HERE = Path(__file__).resolve().parent
MODES = {
    'exact_numeric': 'Exact numeric',
    'interval_numeric': 'Interval numeric',
    'conditional_numeric': 'Conditional numeric',
    'data_correspondence': 'Data correspondence',
    'evidence_only': 'Evidence only',
    'receiving_source': 'Receiving source',
}
PROFILES = {
    'finite_belief': 'Finite belief',
    'benchmark': 'Benchmarks',
    'composition_graph': 'Composition graph',
    'ct_uniformization': 'Continuous-time uniformization',
    'finite_law': 'Finite law',
    'history_quotient': 'History quotient',
    'identification_assurance': 'Identification assurance',
    'identified_model_set': 'Identified model set',
    'native_r1_r5': 'Native R1–R5',
    'nonfinite_dirac': 'Dirac measures',
    'nonfinite_evidence': 'Nonfinite evidence',
    'observation_history': 'Observation history',
    'affine_outer_set': 'Affine outer set',
    'equilibrium_transport': 'Equilibrium transport',
    'r6_marked_path': 'R6 marked paths',
    'r7_clock_margin': 'R7 clock margins',
    'scalar_exp': 'Scalar exponential',
    'source_lineage': 'Source lineage',
    'theorem_evidence': 'Theorem evidence',
    'typed_exchange': 'Typed exchange',
}


# The paths below select saved values. They never calculate model outputs.
def highlights(stem, profile, result):
    records = []

    def select(label, field):
        item = result
        for key in field.split('.'):
            item = item[int(key)] if isinstance(item, list) else item[key]
        check(item is not None, "Missing highlighted field")
        records.append([label, field])

    def pick(title, summary, *pairs):
        for label, field in pairs:
            select(label, field)
        return title, summary, records

    e = 'evidence.' if 'evidence' in result and isinstance(result['evidence'], dict) else ''
    if profile == 'finite_belief':
        return pick('Observe-first policy', 'Compare the best observation-based policy with the best blind action sequence over two physical transitions.',
                    ('Optimal reward', e + 'result.optimum'),('Blind reward', e + 'result.blind'),('Gain', e + 'result.gain'))
    if profile == 'benchmark':
        b = 'candidate.result.result.'
        if stem == 'benchmark_x1':
            return pick('X1 · Terminal reentry', 'Compare the infima for action, update and joint changes under E. The full result also includes L.',
                        *[(f'E / {k}', f'candidate.result.margins.E/{k}.infimum') for k in ('action', 'update', 'joint')])
        if stem == 'benchmark_x1_ae':
            return pick('X1 · Discounted evaluation', 'Inspect the discounted two-player example and its full-history bounds.',
                        ('Discount', b + 'discount'),('Epsilon', b + 'epsilon'),('Full-history bound', b + 'full_history_bound'))
        if stem == 'benchmark_matching_ae':
            return pick('Matching · Regret', 'Compare row and column payoffs and regrets for the supplied strategies.',
                        ('Payoff', b + 'payoff'),('Regret', b + 'regret'),('Exact Nash', b + 'exact_nash'))
        if stem == 'benchmark_transport_ae':
            return pick('Survival transport', 'Compare finite-horizon margins under the original and approximate kernels.',
                        ('Finite margin', b + 'finite_margin'),('Approximate margin', b + 'approximate_finite_margin'),('Lower bound', b + 'margin_lower_bound'))
        check(stem == "benchmark_kite_ae", "Unexpected benchmark case")
        return pick('Kite · Strategy update', 'Inspect the chosen branch, mixing weight and kite condition for the supplied game.',
                    ('Branch', b + 'branch'),('Weight', b + 'weight'),('In kite', b + 'in_kite'))
    if profile == 'composition_graph':
        return pick('R6 and R7 · Joint record', 'Inspect the two linked guarantees. Each keeps its own scope.',
                    ('Outputs', 'outputs'),('Cross-property transport', 'cross_property_transport'))
    if profile == 'ct_uniformization':
        desc = {'endpoint':'Endpoint score', 'signed_endpoint':'Signed endpoint score', 'error':'Error budget', 'killed':'Killed process', 'margin':'Margin budget'}
        kind = stem.removeprefix('ct_').removesuffix('_interval_numeric').removesuffix('_receiving_source')
        return pick('Common clock · '+desc[kind], 'Read the two rational endpoints and the recorded strict threshold decision.',
                    ('Lower endpoint', 'interval.0'),('Upper endpoint', 'interval.1'),('Threshold decision', 'strict_threshold_decision'))
    if profile == 'finite_law':
        return pick('From counts to probabilities', 'Trace the normalization of the two supplied masses on a finite carrier.',
                    ('Raw mass', 'result.raw_mass'),('Total', 'result.total'),('Probability', 'result.probability'))
    if profile == 'history_quotient':
        h = 'result.' if 'result' in result else ''
        return pick('Distinguishable histories', 'Inspect the quotient classes and the largest total variation distance between the specified histories.',
                    ('Classes', h + 'classes'),('Equal signature', h + 'equal_signature'),('Maximum TV', h + 'max_tv'))
    if profile == 'identification_assurance':
        return pick('Compatibility and direction', 'Inspect which models match the population law and whether their signed effects share a direction.',
                    ('Compatible models', 'population_compatible_models'),('Signs', 'accepted_bounds.signs'),('Uniform absolute gap', 'accepted_bounds.uniform_absolute_gap'))
    if profile == 'identified_model_set':
        h = 'evidence.numeric.' if e else ''
        if stem == 'identified_conditional':
            return pick('Conditional model bounds', 'These model bounds retain the sampling conditions specified in the request.',
                        ('Familywise alpha', 'familywise_alpha'),('Signs', 'bounds.signs'),('Minimum absolute effect', 'bounds.min_absolute'))
        return pick('Exact model bounds', 'Read the attainable signs separately from the interval between the signed bounds.',
                    ('Accepted models', h + 'accepted_models'),('Signs', h + 'bounds.signs'),('Minimum absolute effect', h + 'bounds.min_absolute'))
    if profile == 'native_r1_r5':
        return pick('Finite graph · R1 to R5', 'Inspect the linked quotient, belief and residence records for the fixed graph.',
                    ('Optimal reward', 'result.belief.optimum'),('First entry', 'result.residence.first_entry'),('Retryable', 'result.residence.retryable'))
    if profile == 'nonfinite_dirac':
        title = 'Dirac measures · '+('Attainment' if stem.endswith('attainment') else 'Duality')
        return pick(title, 'Inspect the two atoms and the generated proof goal. The receipt contains no executed proof.',
                    ('Left atom', 'model.left_dirac_atom'),('Right atom', 'model.right_dirac_atom'),('Anchor', 'model.anchor'))
    if profile == 'nonfinite_evidence':
        return pick('First-moment theorem', 'Inspect the catalog entry and its stated premises. The receipt records a source lookup.',
                    ('Entry', 'entry.id'),('Compiled proof', 'compiled_proof'))
    if profile == 'observation_history':
        return pick('Policy and monitor', 'Trace the selected policy through observation histories and the recorded monitor event.',
                    ('Attained reward', 'attained_reward'),('Event probability', 'monitor_event_probability'),('Horizon', 'horizon'))
    if profile == 'affine_outer_set':
        h = 'receipt.' if 'receipt' in result else ''
        return pick('Certified outer bounds', 'Inspect the signed extrema on the declared bounded affine polytope.',
                    ('Signed lower', h + 'signed_lower'),('Signed upper', h + 'signed_upper'),('Absolute lower bound', h + 'uniform_absolute_lower_bound'))
    if profile in ('equilibrium_transport', 'r6_marked_path'):
        marked = profile == 'r6_marked_path'
        return pick('R6 · '+('Marked paths' if marked else 'Prefix survival'),
                    'Inspect the transported lower bound and both regret values in their original units.',
                    ('Lower bound', e + 'lower'),('Positive transport', e + 'positive_transport'),('Regret', e + 'regret_original_units'))
    if profile == 'r7_clock_margin':
        kind = {'endpoint':'Endpoint', 'killed':'Killed process', 'signed_endpoint':'Signed endpoint'}
        rec = result['evidence'] if e else result
        return pick('R7 · '+kind[rec['quantity']], 'Compare the margin enclosures across the complete declared finite domain.',
                    ('Reference margin', e + 'reference_margin_interval'),('Approximate margin', e + 'approximate_margin_interval'),
                    ('Transport lower bound', e + 'transport_lower'))
    if profile == 'scalar_exp':
        return pick('Scalar exponential', 'Inspect the rational enclosure for a scalar exponential. No process-law claim is attached.',
                    ('Lower endpoint', 'interval.0'),('Upper endpoint', 'interval.1'),('Threshold relation', 'threshold_relation'))
    if profile == 'source_lineage':
        return pick('Measurement lineage', 'Inspect the selected source row and the recorded prospective chronology check.',
                    ('Selected records', 'selected_records'),('Chronology consistent', 'prospective_chronology_consistent'))
    if profile == 'theorem_evidence':
        return pick('Theorem source reference', 'Trace the declaration to the embedded source text in the request.',
                    ('Declaration', 'declaration'),('Instance proof executed', 'instance_proof_executed'))
    check(profile == "typed_exchange", "Unexpected profile")
    return pick('Rational exchange', 'Inspect the exact encoded rational and the two serialization profiles.',
                ('Source profile', 'witness.source_profile'),('Target profile', 'witness.target_profile'))


def validate_numbers(value):
    # JSON.parse can represent every integer in this snapshot without rounding.
    if isinstance(value, dict):
        for item in value.values():
            validate_numbers(item)
    elif isinstance(value, list):
        for item in value:
            validate_numbers(item)
    elif isinstance(value,(int, float)):
        check(isinstance(value, int) and abs(value) < 2**53, "Number not exactly representable in JS")


def render(root, source, lane):
    cases = []
    for path in sorted((root / "cases").glob("*.receipt")):
        req = path.with_suffix(".request").read_text(encoding="utf-8")
        rec = path.read_text(encoding="utf-8")
        receipt = json.loads(rec)
        validate_numbers([json.loads(req), receipt])
        profile = receipt["profile"]
        title, note, fields = highlights(path.stem, profile, receipt["result"])
        cases.append(dict(id=path.stem, title=title, note=note, fields=fields, profile=profile,
                          mode=receipt["mode"], request=req, receipt=rec,
                          sha=hashlib.sha256(rec.encode()).hexdigest()))
    check({c["profile"] for c in cases} == set(PROFILES) and
          {c["mode"] for c in cases} == set(MODES), "Viewer coverage changed")
    db = dict(commit=source["head"], lane=lane, inventory=source["inventory_sha256"],
              profiles=PROFILES, modes=MODES, cases=cases)
    encoded = json.dumps(db, ensure_ascii=True, separators=(",", ":"))
    encoded = encoded.replace("<", r"\u003c").replace(">", r"\u003e").replace("&", r"\u0026")
    html = (HERE / "viewer.html").read_text(encoding="utf-8").replace("@@SHORT@@", source["head"][:8])
    for ext in ("css", "js"):
        text = (HERE / ("viewer." + ext)).read_text(encoding="utf-8")
        csp = base64.b64encode(hashlib.sha256(text.encode()).digest()).decode()
        html = html.replace("@@" + ext.upper() + "HASH@@", csp).replace("@@" + ext.upper() + "@@", text)
    html = html.replace("@@DATA@@", encoded)
    check("://" not in html and html.count("<script") == html.count("</script>") == 2,
          "Unexpected viewer content")
    (root / "Permansson-47-Examples.html").write_bytes(html.encode())
