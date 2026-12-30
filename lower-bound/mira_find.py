from collections import Counter
import networkx as nx, itertools as it
def parse():
 for line in open("mira_candidates.log"):
    if " edges:" not in line or not line.endswith("\n"):continue
    a,b=line.split(" edges:")
    code=int(a.split("code=")[1].split()[0])
    c=list(map(int,a.split("*2835:")[1].split()))
    G=nx.Graph()
    G.add_edges_from(tuple(map(int,s.split('-'))) for s in b.split())
    yield code,G,c
def cuts(G):
 for k in [2,1]:
    for S in it.combinations(G,k):
        H=G.subgraph(set(G)-set(S))
        T=sorted((sorted(C) for C in nx.connected_components(H) if len(C)>=2),key=len)
        if len(T)>=k+2:
            yield S,T[:k+2]

import numpy as np
from scipy.optimize import least_squares
from scipy.linalg import qr
import json
def find(code,G,c):
    rng=np.random.default_rng(code)
    S,T=min(cuts(G),key=lambda st: tuple(map(len,st[1])))
    fixed=set()
    for C in T:
        if len(C)<5:
            fixed.update(tuple(sorted(e)) for e in G.subgraph(C).edges())
    edges=sorted(tuple(sorted(e)) for e in G.edges() if tuple(sorted(e)) not in fixed)
    last=T[-1] if len(T[-1])==5 else []
    P=G.subgraph(T[0]).number_of_edges()
    k=5-int(c[-1]==0)
    b,r=np.polydiv(c[:k+1],[1,-2*P,P*P])
    assert np.max(np.abs(r))==0
    target=np.sqrt(np.sort(np.r_[np.roots(b).real,P,P]))
    M=np.zeros((10,10),complex)
    for i,j in fixed:M[i,j]=1j;M[j,i]=-1j
    u,v=np.array(edges).T
    def fun(z):
        M[u,v]=1j*z;M[v,u]=-1j*z
        vals,V=np.linalg.eigh(M)
        err=vals[-k:]-target
        deriv=(-2*(V[u,-k:].conj()*V[v,-k:]).imag).T
        if last:
            ev,R=np.linalg.eigh(M[np.ix_(last,last)])
            a=np.argmin(abs(ev-1))
            L=np.zeros(10,complex);L[last]=R[:,a]
            err=np.r_[err,ev[a]-1]
            deriv=np.vstack([deriv,-2*(L[u].conj()*L[v]).imag])
        return err,deriv
    for attempt in range(50):
        q=rng.uniform(.25,1.65,len(edges))*rng.choice([-1,1],len(edges))
        fit=least_squares(lambda x:fun(x)[0],q,jac=lambda x:fun(x)[1],max_nfev=160,gtol=1.e-12)
        z=fit.x
        dif,jac=fun(z)
        if max(abs(dif))>1.e-6 or min(abs(z))<1.e-5:continue
        # choose independent columns of the full trace moment Jacobian
        L=np.eye(10)
        D=[]
        for i in range(1,k-1):
            L=L@M
            D.append((L[u,v].imag))
            L=L@M
        if last:D.append(jac[-1])
        a=qr(np.array(D),pivoting=True)[2][:len(D)]
        if np.linalg.cond(np.array(D)[:,a])>1.e7:continue
        return [code,sorted(fixed),last,a.tolist(),[int(round(x*10**12)) for x in z]]
    print("FAILED",code,T,edges,flush=True)
rows=[]
for j,(code,G,c) in enumerate(parse()):
    out=find(code,G,c)
    if out:rows.append(out)
    if j%100==0:print(j,len(rows),flush=True)
print("Found",len(rows),flush=True)
with open("mira_approx.json","w") as f:json.dump(rows,f)
