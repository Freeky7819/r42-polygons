"""Numerical check (not a proof) of the norm bound on the maximal tensor product
of two identical regular n-gons:  q_k(x) = A + B + k F  <=  2t + k t^2  for 0 < k < k*(n),
with A = |a|^2, B = |b|^2, F = |C|_F^2, t = sec(pi/n), k*(n) = 2t/(2 - t^2) (n >= 5).

The maximal product is a polytope; vertices are found by solving many LPs with random
objectives (HiGHS, seed 1). q_k is convex, so its maximum over the polytope is at a vertex.
Random LPs need not find every vertex, so this supports but does not prove the bound.
Usage: python norm_bound_lp.py 4 5 6 7 8
"""
import numpy as np, sys
from scipy.optimize import linprog
rng = np.random.default_rng(1)

def run(n, K=6000):
    t = 1 / np.cos(np.pi / n); r = np.sqrt(t)
    V = [r * np.array([np.cos(2*np.pi*i/n), np.sin(2*np.pi*i/n)]) for i in range(n)]
    E = []  # extreme local effects: facets of the polygon, c0 + c.a >= 0
    for i in range(n):
        p, q = V[i], V[(i+1) % n]; nrm = np.array([q[1]-p[1], p[0]-q[0]])
        if nrm @ p > 0: nrm = -nrm
        E.append(np.r_[-nrm @ p, nrm])
    Aub, bub = [], []  # variables y = (a1, a2, b1, b2, C11, C12, C21, C22)
    for e in E:
        for f in E:
            Aub.append(-np.r_[f[0]*e[1:], e[0]*f[1:], np.outer(e[1:], f[1:]).ravel()]); bub.append(e[0]*f[0])
    Aub, bub = np.array(Aub), np.array(bub)
    kst = 2*t/(2-t*t) if n >= 5 else None
    kappas = [0.5, 1, 2/t] + ([0.99*kst, 1.01*kst, 1.5*kst] if kst else [5, 20])
    verts = set(); mx = {k: -1 for k in kappas}; arg = {}
    for _ in range(K):
        res = linprog(rng.normal(size=8), A_ub=Aub, b_ub=bub, bounds=[(None, None)]*8, method='highs')
        if res.status != 0: continue
        y = np.round(res.x, 9); key = tuple(y)
        if key in verts: continue
        verts.add(key)
        A, B, F = y[:2] @ y[:2], y[2:4] @ y[2:4], y[4:] @ y[4:]
        for k in kappas:
            if A + B + k*F > mx[k] + 1e-9: mx[k] = A + B + k*F; arg[k] = (A, B, F)
    print(f"n={n} t={t:.4f} kappa*={kst} vertices={len(verts)}")
    for k in kappas:
        print(f"  k={k:.4f} max={mx[k]:.6f} bound 2t+kt^2={2*t+k*t*t:.6f} 2k={2*k:.4f} at (A,B,F)={tuple(round(float(z),4) for z in arg[k])}")

for n in map(int, sys.argv[1:]): run(n)
