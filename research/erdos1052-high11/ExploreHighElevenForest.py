"""Exploratory exact-rational forest bounds, NOT a Lean certificate."""
from fractions import Fraction as F
from sympy import primerange,factorint,nextprime
from math import prod
import sys,json
from ElevenBudgetRefine import refine
T=int(sys.argv[1]) if len(sys.argv)>1 else 1000
B=7; core={7,17,67,83,331,661}
valid={}; parents={}; costs={}; closure={}; sources={}
for p0 in primerange(5,T+1):
 p=int(p0)
 if p in core:continue
 fac={int(q):int(e) for q,e in factorint(p+1).items()};kids={q for q in fac if q>3}
 if any(fac[q]>1 for q in kids) or any(q not in valid for q in kids) or fac.get(3,0)>B:continue
 src={};desc={p};okay=True
 for q in kids:
  for c,s in [(q,p),*sources[q].items()]:
   if c in src and src[c]!=s:okay=False
   src[c]=s
  desc |= closure[q]
 if not okay:continue
 sources[p]=src;closure[p]=desc;valid[p]=kids;costs[p]=fac.get(3,0)
 for q in kids:parents.setdefault(q,[]).append(p)
allp=sorted(valid)
k=int(nextprime((T+1).bit_length()-1))
leaf_tail=1/(1-F(8,3*2**k))
# a>=2^33 implies a>=128, sufficient for a conservative seed factor.
restore=(1+F(1,2**35))*(1+F(1,2**128))*leaf_tail

def compatible(p,E,S):return closure[p].isdisjoint(E) and all(c not in S or S[c]==r for c,r in sources[p].items())
def upper(I,E,S):
 mass=F(8192,6561)*prod(F(p+1,p) for p in I)
 spent=sum(costs[p] for p in I);remain=B-spent
 if remain<0 or mass>=2:return False,None
 poss=[p for p in allp if p not in I and compatible(p,E,S)];ps=set(poss)
 W={}
 def best(c,b):
  lo=2*c*((T+1)//(2*c)+1)-1
  result=F(lo+1,lo-1)
  for r in parents.get(c,[]):
   if r in ps:result=max(result,W[r,b])
  return result
 for b in range(remain+1):
  for p in reversed(poss):
   cost=costs[p]
   W[p,b]=F(0) if cost>b else F(p+1,p)*best(p,b-cost)
 dp=[F(T+2,T)**b for b in range(remain+1)]
 for p in poss:
  if valid[p]:continue
  old=dp[:]
  for b in range(remain+1):
   dp[b]=max([old[b]]+[old[b-j]*W[p,j] for j in range(costs[p],b+1)])
 for c in I-S.keys():
  old=dp[:]
  for b in range(remain+1):dp[b]=max(old[b-j]*best(c,j) for j in range(b+1))
 result=mass*dp[remain]*restore
 return result>=2,(mass,result,remain)

pending=[(0,set(),set(),{})];visited=0
while pending:
 i,I,E,S=pending.pop();visited+=1
 if visited%100==0:print('visited',visited,'pending',len(pending),flush=True)
 possible,detail=upper(I,E,S)
 if not possible:continue
 while i<len(allp) and (allp[i] in I or not compatible(allp[i],E,S)):i+=1
 if i==len(allp):
  data={'included':sorted(I),'excluded':sorted(E),'sources':S,'cutoff':T,'remaining':detail[2]}
  closed,nn=refine(data)
  print('budget refinement',visited,closed,nn,flush=True)
  if not closed:
   closed,nn=refine(data,10**18)
   print('extended budget refinement',visited,closed,nn,flush=True)
  if closed:continue
  print('UNRESOLVED',visited,'included',sorted(I),'mass/upper/budget',detail,flush=True)
  json.dump(data,open('.oma/research/eleven-unresolved-next.json','w'))
  break
 if visited>=20000:print('NODE LIMIT',visited,flush=True);break
 p=allp[i]
 pending.append((i+1,I,E|{p},S))
 pending.append((i+1,I|closure[p],E,S|sources[p]))
else:print('ALL EXPLORATORY BRANCHES CLOSED',visited,flush=True)
print('cutoff',T,'vertices',len(valid),flush=True)
