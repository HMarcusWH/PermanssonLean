/* Receiver-built qualification fixture, never a deployed provider.
 * Compile: cc -std=c11 -O2 -Wall -Wextra -Werror -static -no-pie.
 * Costly modes run only in the real-cgroup harness after preflight.
 */
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>
static void ok(void){if(write(3,"OK\n",3)!=3)_exit(70);}
static double cpu(void){struct timespec t;if(clock_gettime(CLOCK_PROCESS_CPUTIME_ID,&t))_exit(71);return t.tv_sec+t.tv_nsec/1e9;}
static void burn(double s){double end=cpu()+s;volatile unsigned long n=1;while(cpu()<end)n=n*1664525+1013904223;(void)n;}
static void idle(void){struct timespec t={30,0};for(;;)nanosleep(&t,NULL);}
static void fork_cpu(double s){pid_t p=fork();if(p<0)_exit(72);if(!p){burn(s);_exit(0);}}
static void join(int n){for(int i=0;i<n;i++){int s;if(wait(&s)<0||!WIFEXITED(s)||WEXITSTATUS(s))_exit(73);}}
int main(int argc,char **argv){
 if(argc<2)return 64;
 if(!strcmp(argv[1],"ok")){ok();return 0;}
 if(!strcmp(argv[1],"cpu")||!strcmp(argv[1],"failcpu")){
  if(argc!=3)return 64;
  burn(strtod(argv[2],NULL));if(!strcmp(argv[1],"failcpu"))return 1;ok();return 0;}
 if(!strcmp(argv[1],"joint-cpu")){fork_cpu(0.20);fork_cpu(0.20);join(2);ok();return 0;}
 if(!strcmp(argv[1],"joint-memory")){
  for(int i=0;i<2;i++){pid_t p=fork();if(p<0)return 72;if(!p){
   size_t n=60U*1024U*1024U;volatile char *m=mmap(NULL,n,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
   if(m==MAP_FAILED)_exit(74);
   for(size_t j=0;j<n;j+=4096)m[j]=1;
   idle();}}
  join(2);return 75;}
 if(!strcmp(argv[1],"orphan")){
  pid_t p=fork();if(p<0)return 72;if(!p){if(setsid()<0)_exit(76);idle();}
  dprintf(1,"%ld\n",(long)p);return 0;}
 if(!strcmp(argv[1],"sleep-descendants")){
  for(int i=0;i<2;i++){pid_t p=fork();if(p<0)return 72;if(!p){if(setsid()<0)_exit(76);idle();}}
  idle();}
 if(!strcmp(argv[1],"pids")){
  for(int i=0;i<64;i++){pid_t p=fork();if(p<0){if(errno!=EAGAIN)return 77;idle();}if(!p)idle();}
  return 78;}
 if(!strcmp(argv[1],"output")){
  char block[400];memset(block,'x',sizeof block);
  for(int fd=1;fd<=3;fd++){if(write(fd,block,sizeof block)!=(ssize_t)sizeof block)return 79;}
  return 0;}
 if(!strcmp(argv[1],"migration")||!strcmp(argv[1],"reset")){
  if(argc!=3)return 64;
  int fd=open(argv[2],O_WRONLY);if(fd>=0){close(fd);return 80;}
  if(errno!=ENOENT&&errno!=EACCES&&errno!=EPERM)return 81;
  if(setuid(0)==0)return 82;
  ok();return 0;}
 if(!strcmp(argv[1],"network-source")){
  if(argc!=3)return 64;
  int s=socket(AF_INET,SOCK_STREAM,0);if(s>=0){close(s);return 83;}
  if(errno!=EPERM)return 84;
  const char *paths[]={"/etc/passwd","/proc/self/fd/4",argv[2]};
  for(unsigned i=0;i<3;i++){int fd=open(paths[i],O_RDONLY);if(fd>=0){close(fd);return 85;}}
  if(open("/artifact",O_CREAT|O_WRONLY,0600)>=0)return 86;
  ok();return 0;}
 if(!strcmp(argv[1],"input-exec")){
  char *args[]={"input-image",NULL};char *env[]={NULL};
  if(fexecve(0,args,env)!=-1||errno!=EACCES)return 87;
  if(fchmod(0,0700)==0)return 88;
  ok();return 0;}
 return 64;
}
