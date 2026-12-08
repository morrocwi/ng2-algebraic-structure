# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT
"""Standalone exact checks for NG2 final. Python 3.10+, standard library only."""
from fractions import Fraction as Q
from itertools import combinations
import json

def require(b, label):
    if not b: raise ValueError(label)
def mat(a): return tuple(tuple(Q(t) for t in r) for r in a)
def tr(a): return tuple(zip(*a))
def dot(a,b): return sum((u*v for u,v in zip(a,b,strict=True)),Q(0))
def mm(a,b): return tuple(tuple(dot(r,c) for c in tr(b)) for r in a)
def mv(a,b): return tuple(dot(r,b) for r in a)
def eye(n): return mat([[i==j for j in range(n)] for i in range(n)])
def e0(n): return tuple(Q(i==0) for i in range(n))
def add(a,b): return tuple(u+v for u,v in zip(a,b,strict=True))
def scale(s,a): return tuple(s*u for u in a)
def shift(a,s): return tuple(tuple(v-s*(i==j) for j,v in enumerate(r)) for i,r in enumerate(a))
def solve(a,b):
    n=len(a); w=[list(r)+[v] for r,v in zip(a,b,strict=True)]
    for j in range(n):
        k=next((k for k in range(j,n) if w[k][j]),None)
        if k is None: return None
        w[j],w[k]=w[k],w[j]; p=w[j][j]; w[j]=[v/p for v in w[j]]
        for k in range(n):
            if k!=j:
                p=w[k][j]; w[k]=[u-p*v for u,v in zip(w[k],w[j],strict=True)]
    return tuple(r[-1] for r in w)
def det(a):
    n=len(a); w=[list(r) for r in a]; p=Q(1)
    for j in range(n):
        k=next((k for k in range(j,n) if w[k][j]),None)
        if k is None:return Q(0)
        if k!=j:w[k],w[j]=w[j],w[k];p=-p
        v=w[j][j];p*=v
        for k in range(j+1,n):
            s=w[k][j]/v;w[k]=[u-s*t for u,t in zip(w[k],w[j],strict=True)]
    return p
def acquire(a,x):
    v=x;t=[];vs=[]
    for _ in range(len(a)):
        u=mv(a,v);vs.append(v);t.extend((dot(v,v),dot(v,u)));v=u
    return tuple(t),vs
def moments(a,x):
    v=x;t=[]
    for _ in range(2*len(a)):t.append(dot(x,v));v=mv(a,v)
    return tuple(t)
def decode(t,n):
    d=0
    for r in range(1,n+1):
        g=tuple(tuple(t[i+j] for j in range(r)) for i in range(r))
        if not det(g):break
        d=r
    if not d:return (Q(1),),(),()
    g=tuple(tuple(t[i+j] for j in range(d)) for i in range(d));h=tuple(tuple(t[i+j+1] for j in range(d)) for i in range(d))
    c=solve(g,tuple(-t[i+d] for i in range(d)))
    C=tuple(tuple(Q(i==j+1) if j<d-1 else -c[i] for j in range(d)) for i in range(d))
    require(mm(g,C)==h==mm(tr(C),g),'Gram self-adjointness')
    return c+(Q(1),),C,g
def reader(a,x):
    n=len(a); beta=Q(2)-Q(1,2*n); gamma=Q(-1,2*n)
    prev=scale(0,x); cur=x; old=[]; f=[Q(1)]; m=[]
    for j in range(2*n):
        require(f[-1]==gamma**j,'Reader diagonal')
        m.append((dot(x,cur)-dot(f[:-1],m))/f[-1])
        prev,cur=cur,add(add(scale(beta,cur),scale(gamma,mv(a,cur))),scale(-1,prev))
        new=[Q(0)]*(len(f)+1)
        for i,v in enumerate(f):new[i]+=beta*v;new[i+1]+=gamma*v
        for i,v in enumerate(old):new[i]-=v
        old,f=f,new
    return tuple(m)
def verify(a,x):
    require(a==tr(a),'symmetric input');t,vs=acquire(a,x);p,C,g=decode(t,len(a));d=len(p)-1
    require(t==moments(a,x)==reader(a,x),'acquisition equality')
    if d:
        V=tr(vs[:d]);require(mm(tr(V),V)==g and mm(a,V)==mm(V,C),'cyclic embedding')
        v=scale(0,x)
        for k in reversed(p):v=add(mv(a,v),scale(k,x))
        require(not any(v),'annihilation')
    else:require(not any(x),'zero seed')
    return t,p,C,g

def main():
    counts=[];polys=set();deficient=0
    for n in range(2,6):
        edges=list(combinations(range(n),2));count=0
        for mask in range(1<<len(edges)):
            es=[e for j,e in enumerate(edges) if mask>>j&1];seen={0}
            for _ in range(n):
                for i,j in es:
                    if i in seen or j in seen:seen.update((i,j))
            if len(seen)!=n:continue
            L=[[0]*n for _ in range(n)]
            for i,j in es:L[i][i]+=1;L[j][j]+=1;L[i][j]-=1;L[j][i]-=1
            _,p,_,_=verify(mat(L),e0(n));count+=1;polys.add(p);deficient+=len(p)-1<n
        counts.append(count)
    require(counts==[1,4,38,728] and len(polys)==27 and deficient>0,'graph counts')
    L=mat([[1,-1,0,0],[-1,2,-1,0],[0,-1,2,-1],[0,0,-1,1]])
    t,p,C,g=verify(L,e0(4));require(t==(1,1,2,5,14,42,132,428) and p==(0,-4,10,-6,1) and det(g)==1,'P4')
    S=shift(C,2);w=mv(C,mv(S,e0(4)));sw=mv(S,w)
    require(any(w) and mv(S,sw)==scale(2,w) and det(mm((w,sw),tr((w,sw))))>0,'field sector')
    V=tr(acquire(L,e0(4))[1]);require(mv(V,w)==(0,-1,1,0) and mv(V,sw)==(1,-1,1,-1),'source embedding')
    A=mat([[0,1],[1,2]]);B=mat([[1,1],[1,-3]]);ta,pa,_,_=verify(A,e0(2));tb,pb,_,_=verify(B,e0(2))
    require(ta==(1,0,1,2) and tb==(1,1,2,0) and sum(ta)==sum(tb)==4 and sorted(ta)==sorted(tb) and pa==(-1,-2,1) and pb==(-4,2,1),'order collision')
    A=mat([[0,1],[1,0]]);J=mat([[0,-1],[1,0]]);ta,pa,_,_=verify(A,e0(2));tj,_=acquire(J,e0(2))
    require(ta==tj==(1,0,1,0) and pa==(-1,0,1) and moments(J,e0(2))==(1,0,-1,0) and mm(J,J)==mat([[-1,0],[0,-1]]) and det(tr(acquire(J,e0(2))[1]))!=0,'skew spoof')
    require(verify(L,scale(0,e0(4)))[1]==(1,),'zero seed')
    U=mat([[Q(3,5),Q(-4,5)],[Q(4,5),Q(3,5)]]);B=mm(mm(U,A),tr(U));x=mv(U,e0(2))
    require(mm(tr(U),U)==eye(2) and verify(B,x)==verify(A,e0(2)),'rational isometry')
    print(json.dumps({'status':'PASS','arithmetic':'Fraction only','graphs':counts,'total':sum(counts),'rank_deficient':deficient,'distinct_polynomials':len(polys),'controls':['P4 determinant, polynomial, sector, embedding','fixed-seed order collision','skew spoof','zero seed','rational isometry']},indent=2,sort_keys=True))
if __name__=='__main__':main()
