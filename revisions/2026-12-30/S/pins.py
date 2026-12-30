from pathlib import Path as P
import hashlib,os,json,subprocess as sp
assert __debug__
w=P(__file__).resolve().parent
b=P(os.environ['BIN']).resolve()
p=P(os.environ['PKG']).resolve()
s=w/'src'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def run(*c):return sp.check_output(c,text=True,env=dict(PATH='/usr/bin:/bin',HOME=str(P.home()),GIT_OPTIONAL_LOCKS='0')).strip()
g=json.loads((w/'modules.json').read_text())
o=json.loads((w/'baseline/origin.json').read_text())
assert len(g)==81 and {x.name for x in s.iterdir()}=={m+'.lean' for m in g}|{'lake-manifest.json','lakefile.toml','lean-toolchain'}
assert all(x.is_file() and x.stat().st_nlink==1 and not x.is_symlink() for x in s.iterdir())
for n,h in o['project_source_sha256'].items():
 assert sha((w/'baseline' if n.endswith('lakefile.toml') else s)/P(n).name)==h
assert run(b/'lean','--version')==o['lean']
print(o['lean'])
for x in ['lean','leanchecker']: print('binary',x,sha(b/x))
packages=json.loads((s/'lake-manifest.json').read_text())['packages']
assert len(packages)==9 and {m['name']:m['rev'] for m in packages}==o['dependency_commits']
libs=[]
for m in packages:
 n=m['name']
 root=p/n
 assert m['type']=='git' and run('git','-C',root,'rev-parse','HEAD')==m['rev']
 assert not run('git','--no-optional-locks','-C',root,'status','--porcelain','--untracked-files=no')
 lib=root/'.lake/build/lib/lean'
 assert lib.is_dir() or n=='Cli'
 if lib.is_dir():libs.append(lib)
 print(n,m['rev'],lib.is_dir())
libs.append(b.parent/'lib/lean')
for lib in libs:
 for m in g:assert not (lib/(m+'.olean')).exists(),(lib,m)
ext=sorted(set(x for lst in g.values() for x in lst)-set(g))
for x in ext:
 paths=[lib/(x.replace('.','/')+'.olean') for lib in libs]
 f,=[y for y in paths if y.is_file()]
 print('external',x,sha(f))
print('PASS',len(ext),'direct external imports, no project shadow, git tracked clean')
