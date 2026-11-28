"""Exhaustive numerical seed exclusion; not a Lean certificate."""
from sympy import isprime,factorint
from functools import lru_cache
import json,sys
SEED_LIMIT=int(sys.argv[1]) if len(sys.argv)>1 else 10**14
core={7,17,67,83,331,661}
@lru_cache(None)
def closure(q):
 P={q};queue=[q];sources={};cost=0
 for p in queue:
  if p in core:return None
  fs=factorint(p+1);cost+=fs.get(3,0)
  if cost>8:return None
  for c0,e in fs.items():
   c=int(c0)
   if c<=3:continue
   if e>1 or c in sources:return None
   sources[c]=p
   if c not in P:P.add(c);queue.append(c)
 return sorted(P),cost,sources
rows=[];prime_count=0
for k in range(1,SEED_LIMIT//2**35+1):
 q=k*2**35+1
 if q%3!=2 or not isprime(q):continue
 prime_count+=1
 c=closure(q)
 if c:rows.append({'q':q,'support':c[0],'cost':int(c[1]),'sources':c[2]})
print('cutoff',SEED_LIMIT,'prime candidates',prime_count,'survivors',len(rows),flush=True)
for x in rows:print(x,flush=True)
json.dump(rows,open('.oma/research/eleven-high-seeds.json','w'))
