"""Verify the 521 order-ten survivors of mira_small.cpp in exact arithmetic.
Usage: python verify_mira10.py (needs mira_candidates.log and mira_approx.json).
No third-party packages. Use without -O.
"""
import json,itertools as it
from fractions import Fraction as Q
if not __debug__:raise RuntimeError("Run without -O.")
D=10**84
R=Q(1,10**33)
def mm(X,Y):
    Y=list(zip(*Y))
    return [[sum(a*b for a,b in zip(u,v)) for v in Y] for u in X]
def negtrace(X):
    return -sum(r[i] for i,r in enumerate(X))
def inverse(A):
    n=len(A)
    m=[list(r)+[Q(i==j) for j in range(n)] for i,r in enumerate(A)]
    for i in range(n):
        k=next(k for k in range(i,n) if m[k][i])
        m[i],m[k]=m[k],m[i]
        m[i]=[x/m[i][i] for x in m[i]]
        for k in range(n):
            if k!=i:m[k]=[x-m[k][i]*y for x,y in zip(m[k],m[i])]
    return [r[n:] for r in m]

def matching(E):
    if not E:return 0
    a,b=E[0]
    return max(matching(E[1:]),1+matching([e for e in E if a not in e and b not in e]))
def verify(E,c,row):
    code,fixed,L,idx,z=row
    fixed=sorted(map(tuple,fixed))
    assert len(set(fixed))==len(fixed) and set(fixed)<=set(E)
    free=sorted(set(E)-set(fixed))
    assert len(z)==len(free)
    z=[int(x)*(D//10**12) for x in z]
    k=matching(E)
    assert c[0]==2835 and c[k] and not any(c[k+1:]) and k in [4,5]
    # Check that a cut of size s leaves s+2 components with a common
    # positive eigenvalue sqrt(P), hence multiplicity at least two.
    comps=[]
    for a,b in fixed:
        h={a,b}
        for C in comps[:]:
            if C&h:h|=C;comps.remove(C)
        comps.append(h)
    P=sum(set(e)<=comps[0] for e in fixed)
    if L:assert P==1 and len(set(L))==len(L)==5;comps.append(set(L))
    union=set.union(*comps)
    assert sum(map(len,comps))==len(union)
    outside={v for e in E for v in e if v not in union and set(e)&union}
    assert len(comps)==len(outside)+2
    for C in comps:
        if C==set(L):continue
        assert len(C) in (2,3) and sum(set(e)<=C for e in fixed)==P
    for e in free:
        if set(e)<=union:assert set(e)<=set(L)
    assert sum(a*P**(k-j) for j,a in enumerate(c[:k+1]))==0
    assert sum((k-j)*a*P**(k-j-1) for j,a in enumerate(c[:k]))==0

    # Newton sums of the squared positive eigenvalues, with multiplicity.
    c=[Q(v,c[0]) for v in c]
    powers=[Q(0)]
    for j in range(1,k-1):
        powers.append(-j*c[j]-sum(powers[i]*c[j-i] for i in range(1,j)))
    var=[free[j] for j in idx]
    m=len(var)
    assert m==len(set(var))==k-2+bool(L) and m<=4
    def evaluate():
        X=[[0]*10 for i in range(10)]
        for (a,b),w in list(zip(free,z))+[(e,D) for e in fixed]:
            X[a][b]=w;X[b][a]=-w
        A=X
        F=[];J=[]
        for j in range(1,k-1):
            J.append([Q(-4*j*A[a][b],D**(2*j-1)) for a,b in var])
            A=mm(A,X)
            F.append(Q(-negtrace(A),D**(2*j))-2*(-1)**j*powers[j])
            A=mm(A,X)
        if L:
            W=[[X[a][b] if a in L and b in L else 0 for b in range(10)] for a in range(10)]
            W2=mm(W,W);W3=mm(W2,W);W4=mm(W3,W)
            S=Q(negtrace(W2),2*D**2)
            F.append(1-S+S*S/2+Q(negtrace(W4),4*D**4))
            J.append([2*(S-1)*Q(W[a][b],D)+2*Q(W3[a][b],D**3) for a,b in var])
        return F,inverse(J)
    for itn in range(6):
        F,B=evaluate()
        err=[sum(x*y for x,y in zip(row,F)) for row in B]
        if max(map(abs,err))<R/2:break
        for i,j in enumerate(idx):z[j]-=round(D*err[i])
    assert min(map(abs,z))>D*R and max(map(abs,z))<9*D
    assert max(map(abs,err))<R/2
    assert max(sum(map(abs,row)) for row in B)*m*m*10**13*R<Q(1,2)

def exceptional(E,c):
    # Four disjoint unit edges after deleting two hubs. On each edge
    # the hubs see opposite ends or only one hub has any neighbours.
    for a,b in it.combinations(range(10),2):
        N=lambda v:{j if i==v else i for i,j in E if i==v or j==v}
        A,B=N(a),N(b)
        if b in A or A&B or len(A)!=len(B):continue
        pairs=[e for e in E if a not in e and b not in e]
        if len(pairs)!=4 or len(set.union(*map(set,pairs)))!=8:continue
        h=sum(bool(set(e)&A) and bool(set(e)&B) for e in pairs)
        d=len(A)
        if h not in [2,4]:continue
        # (y-1)^2 * (y*(y-1-d)^2 - K), y=x^2
        K=Q(-c[-1],2835)
        if not (0<K<h*h and K!=Q(h*h,2)):continue
        w=d+1
        if [Q(v,2835) for v in c]==[1,-2*w-2,w*w+4*w+1,-K-2*w*w-2*w,2*K+w*w,-K]:
            return d,h,K
    raise AssertionError("unhandled")

data=json.load(open("mira_approx.json"))
rows={r[0]:r for r in data}
seen=set();other=[]
for line in open("mira_candidates.log"):
    if not line.startswith("candidate"):continue
    a,b=line.split(" edges:")
    code=int(a.split("code=")[1].split()[0])
    c=list(map(int,a.split("*2835:")[1].split()))
    E=sorted(tuple(map(int,s.split('-'))) for s in b.split())
    assert code not in seen and len(set(E))==len(E) and len(c)==6
    seen.add(code)
    if code in rows:verify(E,c,rows[code])
    else:other.append(exceptional(E,c))
assert len(rows)==len(data)==518 and len(seen)==521 and len(other)==3
print("Exact certificates:",len(rows),"Two-hub formulas:",other)
