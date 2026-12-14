# Proof

Notation follows the Lean file `lean/R42Statement.lean`.

## Setting

For n ≥ 3 let t_n = sec(π/n) and r_n = √t_n. The vertices of the regular n-gon are
v_i = r_n (cos(2πi/n), sin(2πi/n)), and the local state space is Ω_n = conv{v_i}, embedded as
ṽ_i = (1, v_i) ∈ ℝ³. Local effects are linear functionals e on ℝ³ with e(ṽ_i) ≥ 0 for all i
(the dual cone; normalization plays no role below).

A composite state is a 3×3 matrix M = [[1, bᵀ], [a, C]] (rows: system A, columns: system B).
The maximal tensor product is

  X = { M : M₀₀ = 1, eᵀ M f ≥ 0 for all local effects e of A and f of B }.

The pure product states are P = { ṽ_i ũ_jᵀ } (n·m matrices). A *composite* is any set K with
P ⊆ K ⊆ X; no convexity or closedness is assumed. A reversible map is a linear bijection g with
g(K) = K.

**Theorem.** Let n, m ≥ 4. If g is a linear bijection such that g and g⁻¹ both map P into X, then
there are polygon symmetries R ∈ D_n, S ∈ D_m such that g(M) = R M Sᵀ for all M, or n = m and
g(M) = R Mᵀ Sᵀ for all M. In particular every reversible map of every composite K is of this form.

For n = 3 (a classical trit) the conclusion fails: a controlled reflection is reversible (Step 6).

## Step 1: tight frame

Let H_n = diag(1, 2/t_n, 2/t_n) and H = H_n ⊗ H_m. Since Σ_i ω^i = Σ_i ω^{2i} = 0 for ω = e^{2πi/n}
and n ≥ 3, the mean of v_i is 0 and the mean of v_i v_iᵀ is (t_n/2) I₂. Hence

  (1/n) Σ_i (H_n^{1/2} ṽ_i)(H_n^{1/2} ṽ_i)ᵀ = I₃,

and by tensoring, (1/(nm)) Σ_{p∈P} (H^{1/2} p)(H^{1/2} p)ᵀ = I₉. Every p ∈ P has ⟨p, p⟩_H = 9.

## Step 2: local bound

If (1, a) lies in the local cone then a ∈ Ω_n, and writing a = Σ λ_i v_i gives
t − |a|² = Σ λ_i |v_i − a|² ≥ 0. So |a|² ≤ t, with equality exactly at a vertex.

## Step 3: norm bound on X

Let w_k = −r_A·(unit outward normal of edge k of Ω_A), k = 0…n−1, so that (1, w_k) is a facet
effect: 1 + w_k · v ≥ 0 on Ω_A. Their mean is 0 and their second moment is (t_A/2) I₂. For M ∈ X and each facet effect of B,
conditioning gives a vector of A's cone; Step 2 yields

  |b + Cᵀ w_k|² ≤ t_B (1 + w_k · a)²  (also when the scalar part vanishes).

Averaging over k:

  |b|² + (t_A/2) ‖C‖²_F ≤ t_B + (t_A t_B / 2) |a|²,     (*)

and symmetrically with A and B exchanged. With A₀ = (2/t_A)|a|², B₀ = (2/t_B)|b|²,
C₀ = (4/(t_A t_B))‖C‖²_F, α = 4cos²(π/n), β = 4cos²(π/m), the two inequalities read
C₀ ≤ 2α + 2A₀ − αB₀ and C₀ ≤ 2β + 2B₀ − βA₀. Averaging them,

  ⟨M, M⟩_H = 1 + A₀ + B₀ + C₀ ≤ 1 + α + β + 2sin²(π/m)·A₀ + 2sin²(π/n)·B₀ ≤ 9,

using A₀, B₀ ≤ 2. Equality forces A₀ = B₀ = 2, so a = v_i and b = u_j are vertices; extremality of
v_i under the effects (½, ±f) then forces C = v_i u_jᵀ. Hence **⟨M, M⟩_H ≤ 9 on X, with equality
exactly on P.** (For identical polygons this is the bound q_κ ≤ 2t + κt² at κ = 2/t, below the
threshold κ*(n) = 2t/(2 − t²).)

## Step 4: orthogonality (Blore's argument)

Put G = H^{1/2} g H^{−1/2}. By Step 1, ‖G‖²_F = (1/(nm)) Σ_{p∈P} ⟨g p, g p⟩_H ≤ 9 by Step 3, and
likewise ‖G⁻¹‖²_F ≤ 9. With singular values σ_k,

  18 ≤ Σ (σ_k² + σ_k⁻²) = ‖G‖²_F + ‖G⁻¹‖²_F ≤ 18,

so all σ_k = 1: g is H-orthogonal. Then ⟨g p, g p⟩_H = 9 for every p ∈ P, so g p ∈ P by the
equality case of Step 3. Thus g permutes P.

## Step 5: factorization

Call F_i = {ṽ_i ⊗ ũ_j : j} (size m) and G_j = {ṽ_i ⊗ ũ_j : i} (size n) the fibres. Any three
distinct ṽ_i are linearly independent. **Lemma:** a subset of P with at least four elements spanning
a space of dimension ≤ 3 lies in a single fibre (otherwise four independent product vectors can be
found). Since g is linear and permutes P, it maps fibres to fibres. If n ≠ m, fibre sizes force
g(F_i) = F_{σ(i)} and g(G_j) = G_{τ(j)}, so g(ṽ_i ⊗ ũ_j) = ṽ_{σ(i)} ⊗ ũ_{τ(j)}. If n = m, the
directions are either preserved or all swapped (the swap of factors).

## Step 6: reconstruction and the triangle

H-orthogonality gives ⟨ṽ_{σ(i)}, ṽ_{σ(k)}⟩ = ⟨ṽ_i, ṽ_k⟩, so σ is induced by a linear isometry
R ∈ D_n, and likewise τ by S ∈ D_m. Since P spans ℝ^{3×3}, g = (M ↦ R M Sᵀ) (or with Mᵀ when
swapped). This proves the theorem.

For n = 3 the vectors ṽ₀, ṽ₁, ṽ₂ are an orthogonal basis, every M splits uniquely as
Σ_i ṽ_i y_iᵀ, and M ∈ X iff each y_i lies in B's cone with Σ (y_i)₀ = 1. Applying a reflection of the
m-gon only to y₀ is a linear involution preserving X that is not of local form. The fibre lemma
fails because B-fibres have only three elements. The Lean theorem `triangle_nontrivial` proves this.
