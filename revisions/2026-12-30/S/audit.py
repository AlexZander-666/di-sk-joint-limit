"""Read exact types and multiline #print axioms in frozen order, including names containing apostrophes."""
import hashlib,json,re,sys
from pathlib import Path as P
from collections import Counter
assert __debug__
allow={'propext','Classical.choice','Quot.sound'}
def digest(x):return hashlib.sha256(x.encode()).hexdigest()
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def axiom_list(s):
 if s is None:return []
 a=[x.strip() for x in s.split(',')]
 assert len(a)==len(set(a)) and set(a)<=allow,a
 return a
def parse(module,text):
 src=P('src',module+'.lean').read_text()
 names=re.findall(r'^#check (\S+)$',src,re.M)
 assert names==re.findall(r'^#print axioms (\S+)$',src,re.M)
 assert len(names)==len(set(names))==dict(Audit=612,RevisionAudit=162,LawAudit=235,IntegratedAudit=2)[module]
 head=''
 if module=='Audit':
  assert text.startswith('def P306.JointClaim : Prop :=\n')
  head=text[:text.index('P306.joint_limit : ')]
 at=len(head)
 result={}
 for n in names:
  assert re.compile(re.escape(n)+r'(?:\.\{[\w, ]+\})?\s').match(text,at),n
  end=text.index("\n'"+n+"' ",at)
  typ=text[at:end]
  assert ':' in typ and not re.search(r"\n(?:P306\.|'|PROJECT_DEP |\S+\.lean:\d+:)",typ),n
  record=re.compile("'"+re.escape(n)+r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]+)\])\n").match(text,end+1)
  assert record,n
  result[n]=dict(audit=module,line=text.count('\n',0,at)+1,type=typ,type_sha256=digest(typ),axioms=axiom_list(record[1]))
  at=record.end()
 deps=[]
 if module=='LawAudit':
  deps=re.findall(r'^PROJECT_DEP (\S+)$',text[at:],re.M)
  assert text[at:]==''.join('PROJECT_DEP '+n+'\n' for n in deps)
  required={'P306.Revision.Spine.'+k for k in ['fixed_depth','compatibility','record_law','qualitative','local_package','local_law']}|{'P306.Revision.local_transfer','P306.CountRec.lower','P306.Stop.separate','P306.Stop.dominate'}
  assert required<=set(deps),required-set(deps)
  assert not any(n.startswith(('P306.tv_','P306.tvRate','P306.provedRate','P306.TVBound','P306.joint_limit')) for n in deps)
  assert len(deps)==len(set(deps))==513
 else:assert at==len(text)
 if module=='Audit':
  old={n:dict(type=x['type_sha256'],axioms=x['axioms']) for n,x in result.items()}
  old['#print P306.JointClaim']=digest(head)
  assert old==json.loads(P('baseline/audit-map.json').read_text())
 elif module=='RevisionAudit':
  assert names==[l.split('\t')[-1] for l in P('baseline/additions.tsv').read_text().splitlines()]
 elif module=="IntegratedAudit":assert names==["P306.Revision.Citation.linear","P306.Revision.Citation.common_depth"]
 else:assert names==[l.split('\t')[-1] for l in P('baseline/names.tsv').read_text().splitlines()]
 return result,deps
def named(log=None):
 allnames={}
 tests=[]
 for m in ['Audit','RevisionAudit','LawAudit']:
  frozen=P('baseline',m+'.txt').read_text()
  raw=(log/(m+'.import.log')).read_text() if log else frozen
  expected=parse(m,frozen)
  actual,deps=parse(m,raw)
  assert (actual,deps)==expected and raw==frozen
  assert not allnames.keys()&actual.keys()
  allnames.update(actual)
  def semantics(pair):
   rows,closure=pair
   return [(n,r['type'],r['axioms']) for n,r in rows.items()],closure
  def refuse(k,mut):
   assert mut!=raw
   try:assert semantics(parse(m,mut))==semantics(expected)
   except (ValueError,AssertionError):tests.append(m+'/'+k)
   else:raise RuntimeError('erroneously accepted '+k)
  assert semantics(parse(m,raw.replace('Quot.sound]', '\n Quot.sound]',1)))==semantics(expected)
  refuse('folded_sorry',raw.replace('Quot.sound]', '\n sorryAx]',1))
  refuse('truncated_list',raw.replace('Quot.sound]', 'Quot.sound',1))
  n1,n2,n3=list(actual)[:3]
  i,j,k=[raw.index(actual[n]['type']) for n in (n1,n2,n3)]
  refuse('omission',raw[:i]+raw[j:])
  refuse('duplication',raw[:j]+raw[i:])
  refuse('order',raw[:i]+raw[j:k]+raw[i:j]+raw[k:])
  if m=='Audit':
   refuse('threshold',raw.replace('1152','1151',1))
   refuse('weaker',raw.replace('P306.joint_limit : JointClaim','P306.joint_limit : TVBound',1))
  if m=='RevisionAudit':refuse('changed_type',raw.replace('P306.cost s.path < n','P306.cost s.path ≤ n',1))
  if m=='LawAudit':
   refuse('apostrophe',raw.replace("Finite.quad' ","Finite.quad ",1))
   refuse('rate_dependency',raw.replace('PROJECT_DEP P306.Stop.dominate\n','PROJECT_DEP P306.tv_rate\n',1))
   refuse('missing_compatibility',raw.replace('PROJECT_DEP P306.Revision.Spine.compatibility\n','',1))
 assert len(allnames)==1009
 return allnames,deps,tests
if __name__=='__main__':
 x,d,t=named()
 print('Baseline',len(x),'dependencies',len(d),'negative tests',len(t),Counter(tuple(sorted(r['axioms'])) for r in x.values()))

def expanded(log):
 types,law,tests=named(log)
 a='IntegratedAudit'
 raw=(log/(a+'.import.log')).read_text()
 head=raw[:raw.index('MODULE ')]
 base=P('baseline',a+'.txt').read_text()
 def check(t):
  c,e=parse(a,t)
  assert not e and t==base and not types.keys()&c.keys()
  return c
 changes=[
 ('one_sign','17 * √2 - 20','17 * √2 + 20'),
 ('event_domain','∀ (E : Set Result)','∀ (E : Set Tree)'),
 ('one_depth','∃ k,','∀ E, ∃ k,'),
 ('one_depth_for_both','view k none ⁻¹','view (k + 1) none ⁻¹'),
 ('event_order','∀ᶠ (n : ℕ)','∀ E, ∀ᶠ (n : ℕ)'),
 ('cap_all','∀ A ∈ 𝒫','∃ A ∈ 𝒫'),
 ('weak_mass','< δ ∧','≤ δ ∧'),
 ('event_bound','< 2 * δ','< 3 * δ'),
 ('added_input','(hδ : 0 < δ)','(hδ : 0 < δ) (h : P306.JointClaim)'),
 ('unapproved_axiom','Quot.sound','sorryAx')]
 vals=check(head)
 for label,old,new in changes:
  fake=head.replace(old,new,1)
  assert fake!=head
  try:check(fake)
  except (ValueError,AssertionError):tests.append(a+'/'+label)
  else:raise RuntimeError(label)
 types.update(vals)
 assert len(types)==1011
 return types,law,tests,raw[len(head):]
