"""Deterministic readback of one completed local verification. No Lean invocation."""
import os,sys,json,subprocess as sp,copy,csv,io,re
from pathlib import Path as P
from collections import Counter
assert __debug__
w=P(__file__).resolve().parent
os.chdir(w)
sys.path.insert(0,str(w))
from audit import expanded,sha,digest,axiom_list
def constants(text,g,types,law):
 data={}
 counts={}
 actual=Counter()
 for line in text.splitlines():
  if line.startswith('MODULE '):
   _,m,n=line.split()
   assert m not in counts and m in g and m!='IntegratedAudit'
   counts[m]=int(n)
  else:
   assert line.startswith('DECL '),line[:120]
   module,n,axs,*deps=json.loads(line[5:])
   assert module==m
   actual[m]+=1
   a=sorted(axiom_list(axs or None))
   if n not in data:
    data[n]=dict(module=m,axioms=a,direct=[],by_module={})
   else:
    assert n not in types and re.search(r'\.eq_(1|2|def)$',n) and data[n]['axioms']==a,(m,n)
   assert m not in data[n]['by_module']
   data[n]['by_module'][m]=dict(axioms=a,direct=deps)
   data[n]['direct']=sorted(set(data[n]['direct'])|set(deps))
   data[n]['module']='|'.join(data[n]['by_module'])
 assert set(counts)==set(g)-{'IntegratedAudit'}
 assert len(data)==2771+counts['Citation']+counts['FullAudit'] and sum(actual.values())==2785+counts['Citation']+counts['FullAudit']
 assert counts['Citation']>=2
 assert sum(len(row['by_module'])>1 for row in data.values())==13
 assert all(actual[m]==num for m,num in counts.items())
 assert set(types)<=data.keys(),set(types)-data.keys()
 for n,d in data.items():
  assert set(d['direct'])<=data.keys(),n
  if n in types:assert d['axioms']==sorted(types[n]['axioms']),n
 def closure(n):
  todo=[n]
  seen=set()
  while todo:
   x=todo.pop()
   if x in seen:continue
   seen.add(x)
   todo.extend(data[x]['direct'])
  return sorted(seen)
 closures={n:closure(n) for n in ['P306.joint_limit','P306.Revision.Spine.local_package','P306.Revision.Finite.all_events','P306.Revision.Spine.sampling_law','P306.Revision.Citation.linear','P306.Revision.Citation.common_depth','P306.Revision.atom_product','P306.Revision.Finite.li']}
 linear=set(closures['P306.Revision.Citation.linear'])
 depth=set(closures['P306.Revision.Citation.common_depth'])
 assert {'P306.Revision.exact_children','P306.Revision.actual_values','P306.Query.actual_recursions','P306.Query.product','P306.Revision.times'}<=linear
 assert {'P306.Revision.'+x for x in ['Spine.record_law','Spine.compatibility','Spine.local_law','Spine.fixed_depth','eventually_determined','finite_caps','truncation_loss','visible_le','determined','visible_subset']}<=depth
 assert not any(n.startswith(('P306.tv_','P306.tvRate','P306.provedRate','P306.TVBound','P306.joint_limit','P306.Revision.Spine.qualitative','P306.Stop.tv')) for n in depth)
 assert not any('Citation.' in n for n in closures['P306.joint_limit'])
 assert 'P306.Revision.Finite.Mark' in closures['P306.Revision.Finite.li']
 qual=set(closures['P306.Revision.Spine.local_package'])
 assert set(law)<=qual and not any(n.startswith(('P306.tv_','P306.tvRate','P306.provedRate','P306.TVBound','P306.joint_limit')) for n in qual)
 assert {'P306.Query.actual_recursions','P306.Query.exact_query','P306.joint_tail','P306.tv_all','P306.tv_rate','P306.tv_cutoff'}<=set(closures['P306.joint_limit'])
 assert {'P306.Revision.Finite.dong_one','P306.Revision.Finite.dong_two','P306.Revision.transfer_symmetry'}<=set(closures['P306.Revision.Finite.all_events'])
 assert {'P306.Revision.Spine.trial_match','P306.Revision.Spine.after_history'}<=set(closures['P306.Revision.Spine.sampling_law'])
 return data,closures,counts
import hashlib
o=P(sys.argv[1]).resolve()
g=json.loads(P('modules.json').read_text())
ref=json.loads(P('reference.json').read_text())
log=o/'logs'
assert sha(log/'IntegratedAudit.import.log')==ref['inventory']
types,law,tests,t=expanded(log)
old=(log/'FullAudit.import.log').read_text()
assert [x for x in old.splitlines() if x.startswith('DECL ')]==[x for x in t.splitlines() if x.startswith('DECL ') and not x.startswith(('DECL ["FullAudit",','DECL ["Citation",'))]
data,closures,counts=constants(t,g,types,law)
rows=list(csv.DictReader(P('coverage.tsv').open(),delimiter='\t'))
assert len(types)==len(rows)==len(set(x['name']for x in rows))==1011
assert sum(not x['axioms'] for x in types.values())==192
targets={n:[]for n in types}
for lines,scope,names in list(csv.reader(P('claims.tsv').open(),delimiter='\t'))[1:]:
 for name in names.split():targets['P306.'+name].append(lines)
for x in rows:
 n=x['name'];a=types[n]
 assert x['TeX_direct']==','.join(targets[n])
 assert x['audit']==a['audit'] and int(x['log_line'])==a['line'] and x['type_sha256']==a['type_sha256']
 assert x['axioms']==(','.join(a['axioms']) or 'none') and x['module']==data[n]['module']
for k,item in [('constants',data),('closures',closures)]:
 raw=(json.dumps(item,ensure_ascii=False,indent=2)+'\n').encode()
 assert hashlib.sha256(raw).hexdigest()==ref[k],k
 p=o/(k+'.json')
 if not p.exists():p.open('xb').write(raw)
 assert p.read_bytes()==raw
print('PASS named',len(types),'records',sum(counts.values()),'unique',len(data),'closures',len(closures),'rejected controls',len(tests))
