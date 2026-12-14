"""Numerical check (not a proof) of the frame-and-ball criterion for pairs of regular polygons.
For n-gon A and m-gon B, H = diag(1, (2/t_A) I2, (2/t_B) I2, (4/(t_A t_B)) I4) makes the pure product
states a tight frame with squared H-norm 9. The criterion PASSES if max over the maximal product of
the squared H-norm is 9 and only pure products attain it. Vertices of the maximal product are found
with 6000 random LPs per pair (HiGHS, seed 1). For balls the failure is checked analytically
(a = b = 0, C = I is in the maximal product).
Passing the criterion only shows that reversible maps permute pure products; it does not by itself
show triviality (see the triangle pairs, which pass but admit controlled maps).
"""
import numpy as np, itertools, json
from scipy.optimize import linprog
def poly(n):
    t=1/np.cos(np.pi/n); r=np.sqrt(t)
    V=[r*np.array([np.cos(2*np.pi*i/n),np.sin(2*np.pi*i/n)]) for i in range(n)]
    E=[]
    for i in range(n):
        p,q=V[i],V[(i+1)%n]; nr=np.array([q[1]-p[1],p[0]-q[0]])
        if nr@p>0: nr=-nr
        E.append(np.r_[-nr@p,nr])
    return V,E,t
def run(n,m,K=6000,seed=1):
    rng=np.random.default_rng(seed)
    VA,EA,tA=poly(n); VB,EB,tB=poly(m)
    aA,aB=2/tA,2/tB
    Aub=[];bub=[]
    for e in EA:
        for f in EB:
            Aub.append(-np.r_[f[0]*e[1:],e[0]*f[1:],np.outer(e[1:],f[1:]).ravel()]); bub.append(e[0]*f[0])
    Aub=np.array(Aub);bub=np.array(bub)
    P=[np.r_[a,b,np.outer(a,b).ravel()] for a in VA for b in VB]
    verts={}
    for _ in range(K):
        res=linprog(rng.normal(size=8),A_ub=Aub,b_ub=bub,bounds=[(None,None)]*8,method='highs')
        if res.status==0: verts[tuple(np.round(res.x,9))]=res.x
    norm=lambda y:1+aA*(y[:2]@y[:2])+aB*(y[2:4]@y[2:4])+aA*aB*(y[4:]@y[4:])
    vals=sorted(((norm(y),y) for y in verts.values()),key=lambda z:-z[0])
    mx=vals[0][0]
    top=[y for v,y in vals if v>mx-1e-7]
    inP=[min(np.linalg.norm(y-p) for p in P)<1e-6 for y in top]
    nonP=[v for v,y in vals if min(np.linalg.norm(y-p) for p in P)>1e-6]
    return dict(n=n,m=m,verts=len(verts),max=round(mx,9),target=9.0,n_maximizers=len(top),all_maximizers_in_P=all(inP),
                largest_outside_P=round(nonP[0],6) if nonP else None,
                passes=bool(abs(mx-9)<1e-7 and all(inP)))
out=[]
for n,m in itertools.combinations_with_replacement(range(3,9),2):
    r=run(n,m); out.append(r); print(r,flush=True)
balls=[dict(d=d,product=(1+d)**2,a0_b0_C_identity=1+d**3,passes=1+d**3<(1+d)**2) for d in (2,3,4)]
for b in balls: print(b)
json.dump(dict(polygons=out,balls=balls),open('criterion_results.json','w'),indent=1)
