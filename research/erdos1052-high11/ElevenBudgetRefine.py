"""Exploratory finite forest refinement; arithmetic bounds still require Lean proofs.
Uses the separately enumerated exclusion of charged seed primes <=10^15.
"""
from fractions import Fraction as F
from math import prod
from sympy import factorint,isprime,nextprime
from functools import lru_cache
import json,sys

def refine(data,T=10**14):
 fixed=set(data['included']);E0=set(data['excluded']);known={int(c):r for c,r in data['sources'].items()}
 R=data['remaining'];B=7;used=set(known);forbidden={2,3,7,17,67,83,331,661}|E0
 C={};S={};kids={};parents={};cost={}
 def mass(I):return F(8192,6561)*prod(F(p+1,p) for p in I)
 def insert(p,children,c):
  if p in forbidden or p in C:return False
  if p not in fixed and used.intersection(children):return False
  if any(q not in C for q in children):return False
  desc={p};src={}
  for q in children:
   for d,r in [(q,p),*S[q].items()]:
    if d in src and src[d]!=r:return False
    src[d]=r
   desc |= C[q]
  if p not in fixed:
   if c+sum(cost[q] for q in desc-fixed-{p})>R:return False
   if mass(fixed|desc)>=2:return False
  C[p]=desc;S[p]=src;kids[p]=children;cost[p]=c
  for q in children:parents.setdefault(q,[]).append(p)
  return True
 for p in sorted(fixed):
  fs={int(q):int(e) for q,e in factorint(p+1).items()}
  assert insert(p,{q for q in fs if q>3},fs.get(3,0))
 @lru_cache(None)
 def prime(p):return isprime(p)
 def extend():
  eligible=sorted(C.keys()-used)
  def visit(start,odd,children):
   added=0
   for c in range(R+1):
    shifted=2*3**c*odd
    while shifted<=T+1:
     p=shifted-1
     if p not in C and prime(p):added+=insert(p,children,c)
     shifted*=2
   for i in range(start,len(eligible)):
    q=eligible[i]
    if 2*odd*q>T+1:break
    added+=visit(i+1,odd*q,children|{q})
   return added
  return visit(0,1,set())
 while extend():pass
 print('budget refinement inventory',len(C),'remaining',R,'cutoff',T,flush=True)
 allp=sorted(C);k=int(nextprime((T+1).bit_length()-1))
 restore=(1+F(1,10**15))*(1+F(1,2**128))/(1-F(8,3*2**k))
 def compatible(p,E,incoming):return C[p].isdisjoint(E) and all(c not in incoming or incoming[c]==r for c,r in S[p].items())
 def upper(I,E,incoming):
  m=mass(I);remain=B-sum(cost[p] for p in I)
  if remain<0 or m>=2:return False
  poss=[p for p in allp if p not in I and compatible(p,E,incoming)];ps=set(poss);W={}
  def parent(c,b):
   lo=2*c*((T+1)//(2*c)+1)-1
   return max([F(lo+1,lo-1)]+[W[r,b] for r in parents.get(c,[]) if r in ps])
  for b in range(remain+1):
   for p in reversed(poss):W[p,b]=F(0) if cost[p]>b else F(p+1,p)*parent(p,b-cost[p])
  dp=[F(T+2,T)**b for b in range(remain+1)]
  for p in poss:
   if kids[p]:continue
   old=dp[:]
   for b in range(remain+1):dp[b]=max([old[b]]+[old[b-j]*W[p,j] for j in range(cost[p],b+1)])
  for c in I-incoming.keys():
   old=dp[:]
   for b in range(remain+1):dp[b]=max(old[b-j]*parent(c,j) for j in range(b+1))
  return m*dp[remain]*restore>=2
 pending=[(0,fixed,E0,known)];visited=0
 while pending:
  i,I,E,incoming=pending.pop();visited+=1
  if visited%1000==0:print('budget refine nodes',visited,'pending',len(pending),flush=True)
  if not upper(I,E,incoming):continue
  while i<len(allp) and (allp[i] in I or not compatible(allp[i],E,incoming)):i+=1
  if i==len(allp):print('BUDGET REFINE UNRESOLVED',sorted(I),flush=True);return False,visited
  if visited>20000:return None,visited
  p=allp[i]
  pending.append((i+1,I,E|{p},incoming))
  pending.append((i+1,I|C[p],E,incoming|S[p]))
 return True,visited
if __name__=='__main__':print('exploratory result',refine(json.load(open(sys.argv[1]))),flush=True)
