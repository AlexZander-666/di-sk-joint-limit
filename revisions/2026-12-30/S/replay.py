from pathlib import Path as P
import datetime,os,re,json,sys,subprocess as sp,hashlib,resource,platform,time
if not __debug__:raise SystemExit('Assertions must be enabled')
def utc():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
w=P(__file__).resolve().parent
os.chdir(w)
os.umask(0o077)
assert len(sys.argv)==4
o,pkg,bin=[P(p).resolve()for p in sys.argv[1:]]
assert pkg.is_dir() and bin.is_dir()
assert all(not o.is_relative_to(p)for p in (w,pkg,bin.parent))
assert not any(p.is_symlink()for p in w.rglob('*'))
assert not list(w.rglob('*.olean*'))
assert set(str(p.relative_to(w)) for p in w.rglob('*') if p.is_file())=={x[66:] for x in P('SHA256SUMS').read_text().splitlines()}|{'SHA256SUMS'}
s=w/'src'
start=utc()
t0=time.monotonic()
sig=sha(P('SHA256SUMS'))
def check():
 assert sig==sha(P('SHA256SUMS'))
 sp.run(['sha256sum','--quiet','-c','SHA256SUMS'],check=True)
check()
o.mkdir()
for name in ['cache','lib','tmp','logs']:(o/name).mkdir()
assert not any((o/'lib').iterdir()) and not any((o/'cache').iterdir())
(o/'home').mkdir()
libs=[pkg/x['name']/'.lake/build/lib/lean' for x in json.loads((s/'lake-manifest.json').read_text())['packages']]
env=dict(PATH=str(bin)+':/usr/bin:/bin',HOME=str(o/'home'),LANG='C.UTF-8',BIN=str(bin),PKG=str(pkg),
 LEAN_PATH=':'.join(str(x) for x in [o/'lib',*libs] if x.is_dir()),TMPDIR=str(o/'tmp'),
 LAKE_CACHE_DIR=str(o/'cache'),XDG_CACHE_HOME=str(o/'cache'),GIT_OPTIONAL_LOCKS='0',
 LEAN_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',MKL_NUM_THREADS='1',RAYON_NUM_THREADS='1')
cgroup=P('/proc/self/cgroup').read_text().strip().split('::')[-1]
cg=P('/sys/fs/cgroup')/cgroup.lstrip('/')
print('START',start,sig,cgroup,flush=True)
records=[]
def one(m,phase,args):
 for d in [w,w.parent]:
  for name in ['PAUSE','HOLD','STOP','PAUSE-306','HOLD-306','STOP-306']:
   if (d/name).exists():raise SystemExit(75)
 path=o/'logs'/(m+'.'+phase+'.log')
 t=time.monotonic()
 rec=dict(module=m,phase=phase,command=args,start=utc(),file=str(path.relative_to(o)))
 with path.open('xb') as f:result=sp.run(args,cwd=s,env=env,stdout=f,stderr=sp.STDOUT)
 rec.update(exit=result.returncode,finish=utc(),elapsed=round(time.monotonic()-t,3),sha256=sha(path))
 records.append(rec)
 print(json.dumps(rec),flush=True)
 result.check_returncode()
 if phase=='kernel':assert path.read_text().splitlines()==['replaying '+m],m
 elif phase in ['before','after']:assert path.read_bytes()==P('pins.log').read_bytes()
 elif phase=='build' and m!='IntegratedAudit':assert sha(path)==expected[m],m
 elif phase=='import':
  assert path.read_bytes()==(o/'logs'/(m+'.build.log')).read_bytes()
  if m not in ['FullAudit','IntegratedAudit']: assert path.read_bytes()==(w/'baseline'/(m+'.txt')).read_bytes(),m
g=json.loads(P('modules.json').read_text())
audits=['Audit','RevisionAudit','LawAudit','FullAudit','IntegratedAudit']
expected=json.loads(P('build-expected.json').read_text())
assert set(expected)==set(g)-{'IntegratedAudit'}
pins=['python3','-I',str(w/'pins.py')]
one('pins','before',pins)
objs={}
for m,imp in g.items():
 assert set(imp)&set(g)<=objs.keys()
 obj=o/'lib'/(m+'.olean')
 assert not obj.exists()
 one(m,'build',['lean','-j1','-DwarningAsError=true','-o',str(obj),m+'.lean'])
 assert obj.is_file() and not obj.is_symlink() and obj.stat().st_nlink==1 and obj.stat().st_size
 objs[m]=sha(obj)
 one(m,'kernel',['leanchecker','--verbose',m])
for m in audits:one(m,'import',['lean','-j1','-DwarningAsError=true',m+'.lean'])
one('pins','after',pins)
assert objs=={x.stem:sha(x) for x in (o/'lib').glob('*.olean')}
check()
usage=resource.getrusage(resource.RUSAGE_CHILDREN)
data=dict(S=sig,start=start,finish=utc(),cwd=str(s),worker_env=env,
 platform=platform.platform(),python=sys.version,project_objects_initial=0,cache_initial=0,
 cgroup=cgroup,limits={k:(cg/k).read_text().strip() for k in ['cpu.max','memory.max','memory.peak'] if (cg/k).exists()},
 dependencies=json.loads(P('baseline/origin.json').read_text())['dependency_commits'],
 modules=list(g),objects=objs,records=records,wall_s=round(time.monotonic()-t0,3),
 cpu_s=round(usage.ru_utime+usage.ru_stime,3),peak_child_rss_kib=usage.ru_maxrss)
(o/'build.json').write_text(json.dumps(data,indent=2)+'\n')
print('BUILD_OK',sig,len(g),len(records),sha(o/'build.json'),flush=True)

sp.run([sys.executable,'-IB','check.py',str(o)],env=env,check=True)
check()
