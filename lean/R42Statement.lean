/-
  Reversible dynamics of composites of two regular polygon systems.

  The definitions and the three theorem statements were written and committed before any proof
  existed; the proofs were added afterwards without changing the statements.

  Model: a state of the composite is a 3×3 matrix M = [[1, bᵀ], [a, C]]
  (rows = system A, columns = system B). A local state is the vector (1, a) ∈ ℝ³.
-/
import Mathlib

open Matrix

noncomputable section

namespace R42

/-- t = sec(π/n). -/
def tpar (n : ℕ) : ℝ := 1 / Real.cos (Real.pi / n)

/-- Vertex i of the regular n-gon as the vector (1, r cos, r sin), r = √t. -/
def vtil (n : ℕ) (i : Fin n) : Fin 3 → ℝ :=
  ![1, Real.sqrt (tpar n) * Real.cos (2 * Real.pi * (i : ℝ) / n),
       Real.sqrt (tpar n) * Real.sin (2 * Real.pi * (i : ℝ) / n)]

/-- Local effect (dual cone): a linear functional that is nonnegative on all vertices. -/
def IsEffect (n : ℕ) (e : Fin 3 → ℝ) : Prop :=
  ∀ i : Fin n, 0 ≤ e ⬝ᵥ vtil n i

/-- Maximal tensor product: normalized M on which every product of local effects is ≥ 0. -/
def maxProd (n m : ℕ) : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
  { M | M 0 0 = 1 ∧ ∀ e f, IsEffect n e → IsEffect m f → 0 ≤ e ⬝ᵥ (M *ᵥ f) }

/-- Pure product state (i, j). -/
def prodState (n m : ℕ) (i : Fin n) (j : Fin m) : Matrix (Fin 3) (Fin 3) ℝ :=
  vecMulVec (vtil n i) (vtil m j)

/-- Local symmetry of the n-gon: a linear map of ℝ³ that permutes the vertices. -/
def IsPolySym (n : ℕ) (R : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ i, R *ᵥ vtil n i = vtil n (σ i)

/-- Trivial dynamics: local symmetries, possibly composed with the swap of factors when n = m. -/
def IsTrivial (n m : ℕ) (g : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ R S : Matrix (Fin 3) (Fin 3) ℝ, IsPolySym n R ∧ IsPolySym m S ∧
    ((∀ M, g M = R * M * Sᵀ) ∨ (n = m ∧ ∀ M, g M = R * Mᵀ * Sᵀ))

open Finset Real

/-! ## Tight frame

We first compute both Fourier coefficients, also for a rotated polygon.
The second moment is used again for conditional effects and for the reconstruction. -/

abbrev V := Fin 3 → ℝ
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
abbrev Idx := Fin 3 × Fin 3

def ang (n : ℕ) (i : Fin n) : ℝ := 2 * π * i.val / n

lemma half_angle {n : ℕ} (hn : 3 ≤ n) : 0 < π / n ∧ π / n < π / 2 := by
  have h : (2 : ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  exact ⟨by positivity, div_lt_div_of_pos_left pi_pos (by norm_num) h⟩

lemma cos_half {n : ℕ} (hn : 3 ≤ n) : 0 < cos (π / n) ∧ cos (π / n) < 1 := by
  obtain ⟨h, k⟩ := half_angle hn
  refine ⟨cos_pos_of_mem_Ioo ⟨by linarith, k⟩, ?_⟩
  simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl (show π / n ≤ π by linarith) h

lemma t_gt {n : ℕ} (hn : 3 ≤ n) : 1 < tpar n :=
  (lt_div_iff₀ (cos_half hn).1).2 (by simpa using (cos_half hn).2)

lemma t_pos {n : ℕ} (hn : 3 ≤ n) : 0 < tpar n := lt_trans zero_lt_one (t_gt hn)

lemma root_ang {n : ℕ} (i : Fin n) :
    Complex.exp (↑(ang n i) * Complex.I) =
      Complex.exp (2 * ↑π * Complex.I / n) ^ i.val := by
  rw [← Complex.exp_nat_mul]
  congr 1
  unfold ang
  push_cast
  ring

lemma harmonic {n k : ℕ} (hk : k ≠ 0) (hkn : k < n) (δ : ℝ) :
    (∑ i : Fin n, cos (k * (ang n i + δ))) = 0 ∧
    (∑ i : Fin n, sin (k * (ang n i + δ))) = 0 := by
  let z := Complex.exp (2 * ↑π * Complex.I / n)
  have hz : IsPrimitiveRoot z n := Complex.isPrimitiveRoot_exp n (by omega)
  have s : ∑ i : Fin n, (z ^ k) ^ i.val = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => (z ^ k) ^ j), geom_sum_eq
      (hz.pow_ne_one_of_pos_of_lt hk hkn), ← pow_mul, mul_comm k, pow_mul,
      hz.pow_eq_one, one_pow, sub_self, zero_div]
  have e : ∑ i : Fin n, Complex.exp (↑((k : ℝ) * (ang n i + δ)) * Complex.I) = 0 := by
    calc
      _ = (∑ i : Fin n, (z ^ k) ^ i.val) * Complex.exp (↑k * (δ : ℂ) * Complex.I) := by
        rw [sum_mul]
        refine sum_congr rfl fun i _ => ?_
        rw [← pow_mul, mul_comm k, pow_mul, show z ^ i.val = _ from (root_ang i).symm,
          ← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      _ = 0 := by rw [s, zero_mul]
  constructor
  · simpa only [Complex.re_sum, Complex.exp_ofReal_mul_I_re, Complex.zero_re] using
      congrArg Complex.re e
  · simpa only [Complex.im_sum, Complex.exp_ofReal_mul_I_im, Complex.zero_im] using
      congrArg Complex.im e

def orbit (n : ℕ) (r δ : ℝ) (i : Fin n) : V :=
  ![1, r * cos (ang n i + δ), r * sin (ang n i + δ)]

def moment (r : ℝ) (p : Fin 3) : ℝ := if p = 0 then 1 else r ^ 2 / 2

lemma orbit_moment {n : ℕ} (hn : 3 ≤ n) (r δ : ℝ) (p q : Fin 3) :
    ∑ i : Fin n, orbit n r δ i p * orbit n r δ i q =
      if p = q then (n : ℝ) * moment r p else 0 := by
  let a := fun i : Fin n => ang n i + δ
  obtain ⟨hc, hs⟩ : (∑ i, cos (a i)) = 0 ∧ (∑ i, sin (a i)) = 0 := by
    simpa [a] using harmonic (k := 1) (by decide) (by omega : 1 < n) δ
  obtain ⟨hc2, hs2⟩ : (∑ i, cos (2 * a i)) = 0 ∧ (∑ i, sin (2 * a i)) = 0 := by
    simpa [a] using harmonic (k := 2) (by decide) (by omega : 2 < n) δ
  have ha (i) : ang n i + δ = a i := rfl
  have cc (i) : r * cos (a i) * (r * cos (a i)) =
      r ^ 2 / 2 * (1 + cos (2 * a i)) := by rw [cos_two_mul]; ring
  have ss (i) : r * sin (a i) * (r * sin (a i)) =
      r ^ 2 / 2 * (1 - cos (2 * a i)) := by rw [cos_two_mul_eq_one_sub]; ring
  have cs (i) : r * cos (a i) * (r * sin (a i)) =
      r ^ 2 / 2 * sin (2 * a i) := by rw [sin_two_mul]; ring
  have sc (i) : r * sin (a i) * (r * cos (a i)) =
      r ^ 2 / 2 * sin (2 * a i) := by rw [sin_two_mul]; ring
  fin_cases p <;> fin_cases q <;>
    simp [orbit, moment, ha,
      cc, ss, cs, sc, ← mul_sum, sum_add_distrib, sum_sub_distrib, hc, hs, hc2, hs2] <;> ring

def wt (n : ℕ) (p : Fin 3) : ℝ := if p = 0 then 1 else 2 / tpar n

lemma wt_pos {n : ℕ} (hn : 3 ≤ n) (p : Fin 3) : 0 < wt n p := by
  have := t_pos hn
  unfold wt
  split <;> positivity

lemma frame_one {n : ℕ} (hn : 3 ≤ n) (p q : Fin 3) :
    wt n p * (∑ i : Fin n, vtil n i p * vtil n i q) = if p = q then (n : ℝ) else 0 := by
  have h : vtil n = orbit n (√(tpar n)) 0 := by ext i; simp [orbit, vtil, ang]
  rw [h, orbit_moment hn]
  split
  · have hp := t_pos hn
    simp only [wt, moment, Real.sq_sqrt hp.le]
    split <;> field_simp
  · exact mul_zero _

def pt {n m : ℕ} (u : Fin n × Fin m) : Mat := prodState n m u.1 u.2

def weight (n m : ℕ) (p : Idx) := wt n p.1 * wt m p.2

def coord (X : Mat) (p : Idx) := X p.1 p.2

lemma frame_entry {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) (p q : Idx) :
    weight n m p * (∑ u : Fin n × Fin m, coord (pt u) p * coord (pt u) q) =
      if p = q then (n : ℝ) * m else 0 := by
  rw [Fintype.sum_prod_type]
  calc
    _ = (wt n p.1 * ∑ i, vtil n i p.1 * vtil n i q.1) *
        (wt m p.2 * ∑ j, vtil m j p.2 * vtil m j q.2) := by
      rw [mul_mul_mul_comm (wt n p.1), sum_mul_sum]
      unfold weight
      congr 1
      refine sum_congr rfl fun i _ => ?_
      refine sum_congr rfl fun j _ => ?_
      simp only [pt, coord, prodState, vecMulVec_apply]
      ring
    _ = _ := by
      rw [frame_one hn, frame_one hm]
      simp only [Prod.ext_iff]
      split_ifs <;> simp_all

/-- The average of the outer products, after scaling coordinates by √H, is the identity. -/
theorem tight_frame {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) (p q : Idx) :
    (1 / ((n : ℝ) * m)) * (∑ u : Fin n × Fin m,
      (√(weight n m p) * coord (pt u) p) * (√(weight n m q) * coord (pt u) q)) =
    (1 : Matrix Idx Idx ℝ) p q := by
  simp_rw [mul_mul_mul_comm (√(weight n m p)) _ (√(weight n m q)), ← mul_sum]
  have h := frame_entry hn hm p q
  rw [Matrix.one_apply]
  have hw : 0 < weight n m p := mul_pos (wt_pos hn _) (wt_pos hm _)
  split
  · next e =>
      subst q
      rw [if_pos rfl] at h
      rw [Real.mul_self_sqrt hw.le, h]
      have : n ≠ 0 := by omega
      have : m ≠ 0 := by omega
      field_simp
  · next e =>
      rw [if_neg e] at h
      rw [(mul_eq_zero.mp h).resolve_left hw.ne', mul_zero, mul_zero]

/-! ## Local cone

Choose the vertex with the largest projection in the direction of x. The support inequality
and the nonnegativity of the squared distance also hold when x₀ = 0. -/

def cone (n : ℕ) (x : V) := ∀ e, IsEffect n e → 0 ≤ e ⬝ᵥ x
def rad (x : V) : ℝ := x 1 ^ 2 + x 2 ^ 2
def unitE : V := ![1, 0, 0]

@[simp] lemma vzero {n : ℕ} (i : Fin n) : vtil n i 0 = 1 := rfl
@[simp] lemma unit_dot (x : V) : unitE ⬝ᵥ x = x 0 := by
  simp [unitE, dotProduct, Fin.sum_univ_succ]

lemma unit_effect (n : ℕ) : IsEffect n unitE := fun i => by simp

lemma rad_v {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : rad (vtil n i) = tpar n := by
  change (√(tpar n) * cos (ang n i)) ^ 2 + (√(tpar n) * sin (ang n i)) ^ 2 = _
  rw [mul_pow, mul_pow, Real.sq_sqrt (t_pos hn).le]
  rw [← mul_add, Real.cos_sq_add_sin_sq, mul_one]

lemma local_bound {n : ℕ} (hn : 3 ≤ n) {x : V} (hx : cone n x) :
    rad x ≤ tpar n * x 0 ^ 2 ∧
    (rad x = tpar n * x 0 ^ 2 → ∃ i, x = x 0 • vtil n i) := by
  have : NeZero n := ⟨by omega⟩
  let f (i : Fin n) := x 1 * vtil n i 1 + x 2 * vtil n i 2
  obtain ⟨i, _, hi⟩ := exists_max_image univ f univ_nonempty
  have he : IsEffect n ![f i, -x 1, -x 2] := by
    intro j
    simp [dotProduct, Fin.sum_univ_succ]
    linarith [show x 1 * vtil n j 1 + x 2 * vtil n j 2 ≤ f i from hi j (mem_univ _)]
  have hs := hx _ he
  simp [dotProduct, Fin.sum_univ_succ, f] at hs
  have dist : (x 1 - x 0 * vtil n i 1) ^ 2 + (x 2 - x 0 * vtil n i 2) ^ 2 ≤
      tpar n * x 0 ^ 2 - rad x := by
    rw [← rad_v hn i]
    unfold rad
    linarith
  constructor
  · linarith [sq_nonneg (x 1 - x 0 * vtil n i 1), sq_nonneg (x 2 - x 0 * vtil n i 2)]
  intro h
  rw [h, sub_self] at dist
  have h1 : x 1 = x 0 * vtil n i 1 := by nlinarith [sq_nonneg (x 2 - x 0 * vtil n i 2)]
  have h2 : x 2 = x 0 * vtil n i 2 := by nlinarith [sq_nonneg (x 1 - x 0 * vtil n i 1)]
  refine ⟨i, ?_⟩
  funext k
  fin_cases k
  · simp
  · exact h1
  · exact h2

/-! ## Maximal product -/

lemma flip_max {n m : ℕ} {X : Mat} (h : X ∈ maxProd n m) : Xᵀ ∈ maxProd m n := by
  refine ⟨h.1, fun e f he hf => ?_⟩
  rw [dotProduct_transpose_mulVec]
  exact h.2 f e hf he

lemma conditional {n m : ℕ} {X : Mat} (h : X ∈ maxProd n m) {f : V}
    (hf : IsEffect m f) : cone n (X *ᵥ f) := fun e he => h.2 e f he hf

def col0 (X : Mat) : V := fun i => X i 0
@[simp] lemma mul_unitE (X : Mat) : X *ᵥ unitE = col0 X := by
  funext i
  simp [mulVec, dotProduct, unitE, Fin.sum_univ_succ, col0]

lemma marginal {n m : ℕ} (hn : 3 ≤ n) {X : Mat} (h : X ∈ maxProd n m) :
    rad (col0 X) ≤ tpar n ∧ (rad (col0 X) = tpar n → ∃ i, col0 X = vtil n i) := by
  have hc := conditional h (unit_effect m)
  rw [mul_unitE] at hc
  have h0 : col0 X 0 = 1 := h.1
  simpa only [h0, one_pow, mul_one, one_smul] using local_bound hn hc

def edge (n : ℕ) := orbit n (-√(tpar n)) (π / n)

lemma edge_effect {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : IsEffect n (edge n i) := by
  intro j
  let d := ang n i + π / n - ang n j
  have hπ := Real.pi_pos
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have heq : d * n = (2 * i.val + 1 - 2 * (j.val : ℝ)) * π := by
    unfold d ang
    field_simp
  have bounds : π / n ≤ |d| ∧ |d| ≤ 2 * π - π / n := by
    have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    have hj : (j.val : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
    have hi0 : 0 ≤ (i.val : ℝ) := by positivity
    have hj0 : 0 ≤ (j.val : ℝ) := by positivity
    have ha : |d| * n = |d * n| := by rw [abs_mul, abs_of_pos hn']
    rw [div_le_iff₀ hn', ha]
    constructor
    · rcases le_or_gt j.val i.val with h | h
      · have : (j.val : ℝ) ≤ i.val := by exact_mod_cast h
        nlinarith [le_abs_self (d * n)]
      · have : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
        nlinarith [neg_le_abs (d * n)]
    · rw [le_sub_comm, div_le_iff₀ hn', sub_mul, ha, le_sub_comm, abs_le]
      constructor <;> nlinarith
  have hc : cos d ≤ cos (π / n) := by
    rw [← Real.cos_abs]
    rcases le_total |d| π with hd | hd
    · exact cos_le_cos_of_nonneg_of_le_pi (half_angle hn).1.le hd bounds.1
    rw [← cos_two_pi_sub |d|]
    exact cos_le_cos_of_nonneg_of_le_pi (half_angle hn).1.le (by linarith)
      (by linarith [bounds.2])
  have ht : tpar n * cos (π / n) = 1 := by
    exact one_div_mul_cancel (cos_half hn).1.ne'
  have e : edge n i ⬝ᵥ vtil n j = 1 - (√(tpar n)) ^ 2 * cos d := by
    simp [edge, orbit, dotProduct, Fin.sum_univ_succ, d, Real.cos_sub, vtil, ang]
    ring
  rw [e, Real.sq_sqrt (t_pos hn).le]
  exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hc (t_pos hn).le).trans_eq ht)

lemma edge_sq {n : ℕ} (hn : 3 ≤ n) (x : V) :
    (∑ i, (x ⬝ᵥ edge n i) ^ 2) = n * (x 0 ^ 2 + tpar n / 2 * rad x) := by
  calc
    _ = ∑ p, ∑ q, x p * x q * ∑ i, edge n i p * edge n i q := by
      simp only [dotProduct, sq, sum_mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun q _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    _ = _ := by
      simp [edge, orbit_moment hn, Fin.sum_univ_succ, moment, Real.sq_sqrt (t_pos hn).le, rad]
      ring

def blockSq (X : Mat) : ℝ := rad (X 1) + rad (X 2)

lemma avg_bound {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) {X : Mat} (h : X ∈ maxProd n m) :
    rad (col0 X) + tpar m / 2 * blockSq X ≤
      tpar n * (1 + tpar m / 2 * rad (col0 Xᵀ)) := by
  have H (i : Fin m) := (local_bound hn (conditional h (edge_effect hm i))).1
  have s := sum_le_sum (s := univ) (fun i _ => H i)
  simp only [rad, mulVec, sum_add_distrib, ← mul_sum, edge_sq hm, h.1, one_pow] at s
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < m by exact_mod_cast (show 0 < m by omega))
  simp only [blockSq, rad, col0, transpose_apply] at *
  linarith

def H (n m : ℕ) (X Y : Mat) : ℝ := ∑ p, weight n m p * coord X p * coord Y p

lemma H_blocks {n m : ℕ} {X : Mat} (h : X ∈ maxProd n m) :
    H n m X X = 1 + 2 / tpar n * rad (col0 X) + 2 / tpar m * rad (col0 Xᵀ)
      + 4 / (tpar n * tpar m) * blockSq X := by
  simp [H, Fintype.sum_prod_type, Fin.sum_univ_succ, weight, coord, wt,
    rad, col0, blockSq, h.1, div_eq_mul_inv]
  ring

lemma bound_algebra {t u a b c : ℝ} (ht : 1 < t) (hu : 1 < u)
    (ha : a ≤ t) (hb : b ≤ u)
    (h₁ : a + u / 2 * c ≤ t * (1 + u / 2 * b))
    (h₂ : b + t / 2 * c ≤ u * (1 + t / 2 * a)) :
    let Q := 1 + 2 / t * a + 2 / u * b + 4 / (t * u) * c
    Q ≤ 9 ∧ (Q = 9 → a = t ∧ b = u ∧ c = t * u) := by
  intro Q
  have ht0 : 0 < t := by linarith
  have hu0 : 0 < u := by linarith
  have htu : 0 < t ^ 2 * u ^ 2 := by positivity
  have hA : 0 < 4 * t * (u ^ 2 - 1) := by
    have : 0 < u ^ 2 - 1 := by nlinarith
    positivity
  have hB : 0 < 4 * u * (t ^ 2 - 1) := by
    have : 0 < t ^ 2 - 1 := by nlinarith
    positivity
  have ha' := mul_nonneg hA.le (sub_nonneg.mpr ha)
  have hb' := mul_nonneg hB.le (sub_nonneg.mpr hb)
  have key : 4 * t * (u ^ 2 - 1) * (t - a) + 4 * u * (t ^ 2 - 1) * (u - b)
      ≤ (9 - Q) * (t ^ 2 * u ^ 2) := by
    unfold Q
    field_simp
    linarith [mul_le_mul_of_nonneg_left h₁ ht0.le, mul_le_mul_of_nonneg_left h₂ hu0.le]
  constructor
  · exact sub_nonneg.mp (nonneg_of_mul_nonneg_left ((add_nonneg ha' hb').trans key) htu)
  intro hq
  rw [hq, sub_self, zero_mul] at key
  have eat : a = t := by
    by_contra! h
    linarith [mul_pos hA (sub_pos.mpr (lt_of_le_of_ne ha h))]
  have ebu : b = u := by
    by_contra! h
    linarith [mul_pos hB (sub_pos.mpr (lt_of_le_of_ne hb h))]
  refine ⟨eat, ebu, ?_⟩
  unfold Q at hq
  rw [eat, ebu] at hq
  field_simp at hq
  linarith

def supportE (t : ℝ) (x : V) : V := ![t, -x 1, -x 2]

lemma support_effect {n : ℕ} (hn : 3 ≤ n) {x : V} (hx : rad x = tpar n) :
    IsEffect n (supportE (tpar n) x) := by
  intro i
  have hi := rad_v hn i
  unfold rad at hx hi
  simp [supportE, dotProduct, Fin.sum_univ_succ]
  linarith [sq_nonneg (x 1 - vtil n i 1), sq_nonneg (x 2 - vtil n i 2)]

/-- In the equality case the two supporting effects together force C = a bᵀ. -/
lemma pure_block {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) {X : Mat} (h : X ∈ maxProd n m)
    (ha : rad (col0 X) = tpar n) (hb : rad (col0 Xᵀ) = tpar m)
    (hc : blockSq X = tpar n * tpar m) :
    X = vecMulVec (col0 X) (col0 Xᵀ) := by
  have hs := h.2 _ _ (support_effect hn ha) (support_effect hm hb)
  simp [supportE, dotProduct, mulVec, Fin.sum_univ_succ, col0, h.1] at hs
  let d (i j : Fin 3) := X i j - X i 0 * X 0 j
  have hd : (d 1 1) ^ 2 + (d 1 2) ^ 2 + (d 2 1) ^ 2 + (d 2 2) ^ 2 ≤ 0 := by
    rw [← ha, ← hb] at hs hc
    simp only [blockSq, rad, col0, transpose_apply] at hs hc
    unfold d
    linarith
  have h11 : d 1 1 = 0 := by nlinarith [sq_nonneg (d 1 2), sq_nonneg (d 2 1), sq_nonneg (d 2 2)]
  have h12 : d 1 2 = 0 := by nlinarith [sq_nonneg (d 1 1), sq_nonneg (d 2 1), sq_nonneg (d 2 2)]
  have h21 : d 2 1 = 0 := by nlinarith [sq_nonneg (d 1 1), sq_nonneg (d 1 2), sq_nonneg (d 2 2)]
  have h22 : d 2 2 = 0 := by nlinarith [sq_nonneg (d 1 1), sq_nonneg (d 1 2), sq_nonneg (d 2 1)]
  ext i j
  change X i j = X i 0 * X 0 j
  fin_cases i <;> fin_cases j <;> simp [h.1] <;> apply sub_eq_zero.mp <;> assumption

theorem max_bound {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) {X : Mat} (h : X ∈ maxProd n m) :
    H n m X X ≤ 9 ∧ (H n m X X = 9 → ∃ u : Fin n × Fin m, X = pt u) := by
  obtain ⟨ha, ha'⟩ := marginal hn h
  obtain ⟨hb, hb'⟩ := marginal hm (flip_max h)
  have ht := avg_bound hm hn (flip_max h)
  have he : blockSq Xᵀ = blockSq X := by simp [blockSq, rad]; ring
  rw [transpose_transpose, he] at ht
  rw [H_blocks h]
  obtain ⟨hQ, heq⟩ := bound_algebra (t_gt hn) (t_gt hm) ha hb (avg_bound hn hm h) ht
  refine ⟨hQ, fun e => ?_⟩
  obtain ⟨ea, eb, ec⟩ := heq e
  obtain ⟨i, hi⟩ := ha' ea
  obtain ⟨j, hj⟩ := hb' eb
  refine ⟨(i, j), (pure_block hn hm h ea eb ec).trans ?_⟩
  rw [hi, hj]
  rfl

/-! ## Blore's inequality in frame coordinates -/

lemma H_comm (n m : ℕ) (X Y : Mat) : H n m X Y = H n m Y X := by
  exact sum_congr rfl fun _ _ => by ring

def pair (n m : ℕ) (Y : Mat) : Mat →ₗ[ℝ] ℝ where
  toFun X := H n m X Y
  map_add' X Z := by
    simp [H, coord, mul_add, add_mul, sum_add_distrib]
  map_smul' c X := by
    simp [H, coord, mul_sum]
    exact sum_congr rfl fun _ _ => by ring

lemma reproduce {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) (X : Mat) :
    ∑ u : Fin n × Fin m, H n m X (pt u) • pt u = ((n : ℝ) * m) • X := by
  ext i j
  let q : Idx := (i,j)
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  change ∑ u : Fin n × Fin m, H n m X (pt u) * coord (pt u) q = ↑n * ↑m * coord X q
  simp only [H, sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ p, (if p = q then (n : ℝ) * m else 0) * coord X p := by
      refine sum_congr rfl fun p _ => ?_
      rw [← frame_entry hn hm, mul_sum, sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by simp

lemma count_pos {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) : 0 < (n : ℝ) * m := by
  exact_mod_cast Nat.mul_pos (by omega : 0 < n) (by omega : 0 < m)

lemma on_frame {W : Type} [AddCommGroup W] [Module ℝ W] {n m : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) (f g : Mat →ₗ[ℝ] W)
    (h : ∀ u : Fin n × Fin m, f (pt u) = g (pt u)) (X : Mat) : f X = g X := by
  apply smul_right_injective W (count_pos hn hm).ne'
  change ((n : ℝ) * m) • f X = ((n : ℝ) * m) • g X
  rw [← map_smul, ← map_smul, ← reproduce hn hm X, map_sum, map_sum]
  exact sum_congr rfl fun u _ => by rw [map_smul, map_smul, h u]

lemma parseval {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) (X : Mat) (f : Mat →ₗ[ℝ] ℝ) :
    ∑ u : Fin n × Fin m, H n m X (pt u) * f (pt u) = ↑n * ↑m * f X := by
  simpa only [map_sum, map_smul, smul_eq_mul] using congrArg f (reproduce hn hm X)

def gram (n : ℕ) (i j : Fin n) : ℝ := ∑ k, wt n k * vtil n i k * vtil n j k

lemma gram_diag {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : gram n i i = 3 := by
  have he := rad_v hn i
  unfold rad at he
  have h := t_pos hn
  simp [gram, wt, Fin.sum_univ_succ]
  field_simp
  linarith

lemma gram_pt {n m : ℕ} (u v : Fin n × Fin m) :
    H n m (pt u) (pt v) = gram n u.1 v.1 * gram m u.2 v.2 := by
  unfold H gram
  rw [Fintype.sum_prod_type, sum_mul_sum]
  refine sum_congr rfl fun i _ => ?_
  refine sum_congr rfl fun j _ => ?_
  simp only [weight, coord, pt, prodState, vecMulVec_apply]
  ring

lemma pt_norm {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) (u : Fin n × Fin m) :
    H n m (pt u) (pt u) = 9 := by
  rw [gram_pt, gram_diag hn, gram_diag hm]
  norm_num

/-- The sum of (Aᵢⱼ − Bⱼᵢ)² is the coordinate form of the sum of (σ − σ⁻¹)².
    This also gives the equality condition without choosing singular vectors. -/
lemma sum_squares {ι : Type} [Fintype ι] (A B : ι → ι → ℝ) (c : ℝ)
    (ha : ∀ i, ∑ j, A i j * A i j ≤ c)
    (hb : ∀ j, ∑ i, B j i * B j i ≤ c)
    (hab : ∀ i, ∑ j, A i j * B j i = c) : ∀ i j, A i j = B j i := by
  have sa := sum_le_sum (s := univ) (fun i _ => ha i)
  have sb := sum_le_sum (s := univ) (fun j _ => hb j)
  rw [sum_comm] at sb
  have s : ∑ i, ∑ j, (A i j - B j i) ^ 2 ≤ 0 := by
    have eq (a b : ℝ) : (a - b) ^ 2 = a*a + b*b - 2*(a*b) := by ring
    simp only [eq, sum_sub_distrib, sum_add_distrib, ← mul_sum, hab]
    linarith
  intro i j
  have h : (A i j - B j i) ^ 2 ≤ 0 := calc
    _ ≤ ∑ j, (A i j - B j i) ^ 2 := single_le_sum (fun _ _ => sq_nonneg _) (mem_univ j)
    _ ≤ ∑ i, ∑ j, (A i j - B j i) ^ 2 :=
      single_le_sum (f := fun i => ∑ j, (A i j - B j i)^2) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)
    _ ≤ _ := s
  nlinarith

lemma v_inj {n : ℕ} (hn : 3 ≤ n) : Function.Injective (vtil n) := by
  intro i j h
  have hp := Real.sqrt_pos.mpr (t_pos hn)
  have hc : cos (ang n i) = cos (ang n j) :=
    mul_left_cancel₀ hp.ne' (congrFun h 1)
  have hs : sin (ang n i) = sin (ang n j) :=
    mul_left_cancel₀ hp.ne' (congrFun h 2)
  apply Fin.ext
  apply (Complex.isPrimitiveRoot_exp n (by omega)).pow_inj i.isLt j.isLt
  rw [← root_ang i, ← root_ang j, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, hc, hs]

lemma pt_inj {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) :
    Function.Injective (pt (n := n) (m := m)) := by
  intro u v h
  apply Prod.ext
  · apply v_inj hn
    funext k
    simpa [pt, prodState, vecMulVec_apply] using congrArg (fun X : Mat => X k 0) h
  · apply v_inj hm
    funext k
    simpa [pt, prodState, vecMulVec_apply] using congrArg (fun X : Mat => X 0 k) h

abbrev Aut := Mat ≃ₗ[ℝ] Mat

theorem blore {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) (g : Aut)
    (hg : ∀ u : Fin n × Fin m, g (pt u) ∈ maxProd n m)
    (hi : ∀ u : Fin n × Fin m, g.symm (pt u) ∈ maxProd n m) :
    (∀ X Y, H n m (g X) (g Y) = H n m X Y) ∧
    ∃ σ : Equiv.Perm (Fin n × Fin m), ∀ u, g (pt u) = pt (σ u) := by
  let A (g : Aut) (u v : Fin n × Fin m) := H n m (g (pt u)) (pt v)
  have bd (f : Aut) (hf : ∀ u : Fin n × Fin m, f (pt u) ∈ maxProd n m)
      (u : Fin n × Fin m) : ∑ v, A f u v * A f u v ≤ (n : ℝ) * m * 9 := by
    let X := f (pt u)
    calc
      _ = ∑ v : Fin n × Fin m, H n m X (pt v) * pair n m X (pt v) :=
        sum_congr rfl fun v _ => congrArg (H n m X (pt v) * ·) (H_comm n m X (pt v))
      _ = ↑n * ↑m * pair n m X X := parseval hn hm X (pair n m X)
      _ ≤ _ := mul_le_mul_of_nonneg_left (max_bound hn hm (hf u)).1 (count_pos hn hm).le
  have mixed (u : Fin n × Fin m) : ∑ v, A g u v * A g.symm v u = (n : ℝ) * m * 9 := by
    have e := parseval hn hm (g (pt u)) ((pair n m (pt u)).comp g.symm.toLinearMap)
    have h : ((pair n m (pt u)).comp g.symm.toLinearMap) (g (pt u)) = 9 := by
      change H n m (g.symm (g (pt u))) (pt u) = 9
      rw [g.symm_apply_apply, pt_norm hn hm]
    rw [h] at e
    exact e
  have adj := sum_squares _ _ _ (bd g hg) (bd g.symm hi) mixed
  have adj₁ (u : Fin n × Fin m) (Y : Mat) :
      H n m Y (g (pt u)) = H n m (g.symm Y) (pt u) := by
    apply on_frame hn hm (pair n m (g (pt u))) ((pair n m (pt u)).comp g.symm.toLinearMap) _ Y
    intro v
    exact (H_comm _ _ _ _).trans (adj u v)
  have orth (X Y : Mat) : H n m (g X) (g Y) = H n m X Y := by
    apply on_frame hn hm ((pair n m (g Y)).comp g.toLinearMap) (pair n m Y) _ X
    intro u
    have e := adj₁ u (g Y)
    rw [g.symm_apply_apply, H_comm, H_comm n m Y] at e
    exact e
  refine ⟨orth, ?_⟩
  choose σ hσ using fun u => (max_bound hn hm (hg u)).2
    ((orth _ _).trans (pt_norm hn hm u))
  have hs : Function.Injective σ := by
    intro u v e
    apply pt_inj hn hm
    exact g.injective ((hσ u).trans ((congrArg pt e).trans (hσ v).symm))
  exact ⟨Equiv.ofBijective σ ((Fintype.bijective_iff_injective_and_card σ).mpr ⟨hs, rfl⟩), hσ⟩

/-! ## Fibres

A linear functional through two points of the circle separates every third point. For a
repeated point we use the tangent. -/

lemma chord_aux (u v x y s t : ℝ)
    (hx : x ^ 2 + y ^ 2 + 2 * (u*x + v*y) = 0)
    (hs : s ^ 2 + t ^ 2 + 2 * (u*s + v*t) = 0)
    (hd : x*t - y*s = 0) (hne : x ≠ 0 ∨ y ≠ 0) :
    x*s + y*t = s ^ 2 + t ^ 2 := by
  rcases hne with h | h
  · apply mul_left_cancel₀ h
    linear_combination s * hx - x * hs + (y + 2*v) * hd
  · apply mul_left_cancel₀ h
    linear_combination t * hx - y * hs - (x + 2*u) * hd

lemma chord (a b c : V) (hab : rad a = rad b) (hac : rad a = rad c)
    (ab : b 1 ≠ a 1 ∨ b 2 ≠ a 2) (ac : c 1 ≠ a 1 ∨ c 2 ≠ a 2)
    (bc : b 1 ≠ c 1 ∨ b 2 ≠ c 2) :
    (b 1 - a 1) * (c 2 - a 2) - (b 2 - a 2) * (c 1 - a 1) ≠ 0 := by
  intro hd
  unfold rad at hab hac
  have E (w : V) (hw : a 1 ^ 2 + a 2 ^ 2 = w 1 ^ 2 + w 2 ^ 2) :
      (w 1 - a 1) ^ 2 + (w 2 - a 2) ^ 2 +
        2 * (a 1 * (w 1 - a 1) + a 2 * (w 2 - a 2)) = 0 := by linarith
  have h₁ := chord_aux _ _ _ _ _ _ (E b hab) (E c hac) hd (by simpa [sub_eq_zero] using ab)
  have h₂ := chord_aux _ _ _ _ _ _ (E c hac) (E b hab) (by linarith) (by simpa [sub_eq_zero] using ac)
  rcases bc with h | h
  · linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h), sq_nonneg (b 2 - c 2)]
  · linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h), sq_nonneg (b 1 - c 1)]

lemma sep_vertex {n : ℕ} (hn : 3 ≤ n) {i j k : Fin n} (ij : i ≠ j) (ik : i ≠ k) :
    ∃ e : V, e ⬝ᵥ vtil n i ≠ 0 ∧ e ⬝ᵥ vtil n j = 0 ∧ e ⬝ᵥ vtil n k = 0 := by
  have diff {p q : Fin n} (hp : p ≠ q) :
      vtil n p 1 ≠ vtil n q 1 ∨ vtil n p 2 ≠ vtil n q 2 := by
    by_contra! h
    apply hp
    apply v_inj hn
    funext l
    fin_cases l
    · rfl
    · exact h.1
    · exact h.2
  by_cases jk : j = k
  · subst k
    refine ⟨supportE (tpar n) (vtil n j), ?_, ?_, ?_⟩
    · intro e
      simp [supportE, dotProduct, Fin.sum_univ_succ] at e
      have ei := rad_v hn i
      have ej := rad_v hn j
      unfold rad at ei ej
      rcases diff ij with h | h
      · linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h), sq_nonneg (vtil n i 2 - vtil n j 2)]
      · linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h), sq_nonneg (vtil n i 1 - vtil n j 1)]
    all_goals
      have ej := rad_v hn j
      unfold rad at ej
      simp [supportE, dotProduct, Fin.sum_univ_succ]
      linarith
  let a := vtil n j
  let b := vtil n k
  refine ⟨![a 1*b 2 - a 2*b 1, a 2-b 2, b 1-a 1], ?_, ?_, ?_⟩
  · intro e
    apply chord a b (vtil n i) ((rad_v hn j).trans (rad_v hn k).symm)
      ((rad_v hn j).trans (rad_v hn i).symm) (diff (Ne.symm jk)) (diff ij) (diff ik.symm)
    simp [dotProduct, Fin.sum_univ_succ] at e
    linarith
  all_goals simp [dotProduct, Fin.sum_univ_succ, a, b]; ring

def aligned {n m : ℕ} (u v : Fin n × Fin m) : Prop := u.1 = v.1 ∨ u.2 = v.2

lemma isolate {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    (x : Fin 4 → Fin n × Fin m) (hx : Function.Injective x)
    (h : ¬aligned (x 0) (x 1)) (i : Fin 4) :
    ∃ e f : V, (e ⬝ᵥ vtil n (x i).1) * (f ⬝ᵥ vtil m (x i).2) ≠ 0 ∧
      ∀ j, j ≠ i → (e ⬝ᵥ vtil n (x j).1) * (f ⬝ᵥ vtil m (x j).2) = 0 := by
  let A (j : Fin 4) := (x i).1 ≠ (x j).1
  let B (j : Fin 4) := (x i).2 ≠ (x j).2
  have diff (j : Fin 4) (hij : i ≠ j) : A j ∨ B j := by
    unfold A B
    by_contra! e
    exact hij (hx (Prod.ext e.1 e.2))
  have four : ∀ i : Fin 4, ∃ a b c, i ≠ a ∧ i ≠ b ∧ i ≠ c ∧
      ∀ j : Fin 4, j = i ∨ j = a ∨ j = b ∨ j = c := by decide
  obtain ⟨a,b,c,ha,hb,hc,cover⟩ := four i
  have ha' := diff a ha
  have hb' := diff b hb
  have hc' := diff c hc
  have someA : A a ∨ A b ∨ A c := by
    unfold A
    unfold aligned at h
    have h0 := cover 0
    have h1 := cover 1
    grind only
  have someB : B a ∨ B b ∨ B c := by
    unfold B
    unfold aligned at h
    have h0 := cover 0
    have h1 := cover 1
    grind only
  have split : ∃ r s t u, A r ∧ A s ∧ B t ∧ B u ∧
      ∀ j, j ≠ i → j = r ∨ j = s ∨ j = t ∨ j = u := by
    have choices : (A a ∧ A b ∧ B c) ∨ (A a ∧ A c ∧ B b) ∨ (A b ∧ A c ∧ B a) ∨
        (B a ∧ B b ∧ A c) ∨ (B a ∧ B c ∧ A b) ∨ (B b ∧ B c ∧ A a) := by
      clear_value A B
      grind only
    rcases choices with h' | h' | h' | h' | h' | h'
    · exact ⟨a,b,c,c,h'.1,h'.2.1,h'.2.2,h'.2.2, fun j hj => by specialize cover j; grind only⟩
    · exact ⟨a,c,b,b,h'.1,h'.2.1,h'.2.2,h'.2.2, fun j hj => by specialize cover j; grind only⟩
    · exact ⟨b,c,a,a,h'.1,h'.2.1,h'.2.2,h'.2.2, fun j hj => by specialize cover j; grind only⟩
    · exact ⟨c,c,a,b,h'.2.2,h'.2.2,h'.1,h'.2.1, fun j hj => by specialize cover j; grind only⟩
    · exact ⟨b,b,a,c,h'.2.2,h'.2.2,h'.1,h'.2.1, fun j hj => by specialize cover j; grind only⟩
    · exact ⟨a,a,b,c,h'.2.2,h'.2.2,h'.1,h'.2.1, fun j hj => by specialize cover j; grind only⟩
  obtain ⟨r,s,t,u,hr,hs,ht,hu,hcov⟩ := split
  obtain ⟨e,he,er,es⟩ := sep_vertex hn hr hs
  obtain ⟨f,hf,ft,fu⟩ := sep_vertex hm ht hu
  refine ⟨e,f,mul_ne_zero he hf, fun j hj => ?_⟩
  rcases hcov j hj with e | e | e | e <;> rw [e] <;> first | rw [er, zero_mul] | rw [es, zero_mul] | rw [ft, mul_zero] | rw [fu, mul_zero]

lemma test_pt {n m : ℕ} (u : Fin n × Fin m) (e f : V) :
    e ⬝ᵥ (pt u *ᵥ f) = (e ⬝ᵥ vtil n u.1) * (f ⬝ᵥ vtil m u.2) := by
  rw [pt, prodState, dotProduct_mulVec, vecMul_vecMulVec, smul_dotProduct,
    smul_eq_mul, dotProduct_comm (vtil m u.2)]

lemma four_independent {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    (x : Fin 4 → Fin n × Fin m) (hx : Function.Injective x) (h : ¬aligned (x 0) (x 1)) :
    LinearIndependent ℝ (pt ∘ x) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  obtain ⟨e,f,hi,hj⟩ := isolate hn hm x hx h i
  have he := congrArg (fun M : Mat => e ⬝ᵥ (M *ᵥ f)) hc
  simp only [Function.comp_apply, sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul,
    smul_eq_mul, zero_mulVec, dotProduct_zero, test_pt] at he
  rw [sum_eq_single i (fun j _ hji => by rw [hj j hji, mul_zero]) (by simp)] at he
  exact (mul_eq_zero.mp he).resolve_right hi

lemma extend_pair {l : ℕ} (hl : 4 ≤ l) (a b : Fin l) (hab : a ≠ b) :
    ∃ z : Fin 4 → Fin l, Function.Injective z ∧ z 0 = a ∧ z 1 = b := by
  obtain ⟨c, _, hc⟩ := exists_mem_notMem_of_card_lt_card
    (s := {a,b}) (t := univ) (by simp [hab]; omega)
  simp at hc
  obtain ⟨d, _, hd⟩ := exists_mem_notMem_of_card_lt_card
    (s := {c,a,b}) (t := univ) (by simp [hc.1, hc.2, hab]; omega)
  simp at hd
  refine ⟨![a,b,c,d], ?_, rfl, rfl⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> grind

/-- Every family of at least four distinct product vertices of rank at most three
    lies in a single fibre. If two points differed in both coordinates, these two
    and any two further points would give four independent vectors. -/
theorem fibre {n m l : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) (hl : 4 ≤ l)
    (x : Fin l → Fin n × Fin m) (hx : Function.Injective x)
    (U : Submodule ℝ Mat) (hr : Module.finrank ℝ U ≤ 3) (hu : ∀ i, pt (x i) ∈ U) :
    ∀ a b, aligned (x a) (x b) := by
  intro a b
  by_contra h
  have hab : a ≠ b := by rintro rfl; exact h (.inl rfl)
  obtain ⟨z, hz, za, zb⟩ := extend_pair hl a b hab
  let y (i : Fin 4) : U := ⟨pt (x (z i)), hu (z i)⟩
  have hi : LinearIndependent ℝ y := by
    apply LinearIndependent.of_comp U.subtype
    exact four_independent hn hm (x ∘ z) (hx.comp hz) (by simpa only [Function.comp_apply, za, zb])
  have := hi.fintype_card_le_finrank.trans hr
  norm_num at this

def leftTensor (v : V) : V →ₗ[ℝ] Mat where
  toFun w := vecMulVec v w
  map_add' := vecMulVec_add v
  map_smul' c w := vecMulVec_smul c v w

def rightTensor (v : V) : V →ₗ[ℝ] Mat where
  toFun w := vecMulVec w v
  map_add' x y := add_vecMulVec x y v
  map_smul' c w := smul_vecMulVec c w v

lemma aligned_map {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m) (g : Aut)
    (σ : Equiv.Perm (Fin n × Fin m)) (hs : ∀ u, g (pt u) = pt (σ u)) :
    ∀ u v, aligned u v → aligned (σ u) (σ v) := by
  have rank (f : V →ₗ[ℝ] Mat) : Module.finrank ℝ (LinearMap.range f) ≤ 3 := by
    simpa [V, Module.finrank_pi] using f.finrank_range_le
  rintro ⟨i,j⟩ ⟨k,l⟩ (h|h)
  · change i = k at h
    subst k
    let f := g.toLinearMap.comp (leftTensor (vtil n i))
    exact fibre (by omega) (by omega) hm (fun j => σ (i,j))
      (fun _ _ e => congrArg Prod.snd (σ.injective e)) f.range (rank f)
      (fun j => ⟨vtil m j, hs (i,j)⟩) j l
  · change j = l at h
    subst l
    let f := g.toLinearMap.comp (rightTensor (vtil m j))
    exact fibre (by omega) (by omega) hn (fun i => σ (i,j))
      (fun _ _ e => congrArg Prod.fst (σ.injective e)) f.range (rank f)
      (fun i => ⟨vtil n i, hs (i,j)⟩) i k

lemma uniform {n m l : ℕ} (x : Fin l → Fin n × Fin m) (h : ∀ i j, aligned (x i) (x j)) :
    (∀ i j, (x i).1 = (x j).1) ∨ (∀ i j, (x i).2 = (x j).2) := by
  by_cases a : ∀ i j, (x i).1 = (x j).1
  · exact .inl a
  push Not at a
  obtain ⟨u,v,huv⟩ := a
  right
  intro i j
  have h₁ := h u v
  have h₂ := h u i
  have h₃ := h v i
  have h₄ := h u j
  have h₅ := h v j
  unfold aligned at *
  grind only

def factored {n m : ℕ} (σ : Equiv.Perm (Fin n × Fin m)) : Prop :=
  ∃ (s : Equiv.Perm (Fin n)) (t : Equiv.Perm (Fin m)), ∀ i j, σ (i,j) = (s i, t j)

def permOfInj {n : ℕ} (f : Fin n → Fin n) (h : Function.Injective f) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨h, rfl⟩)

lemma factor_grid {n m : ℕ} (σ : Equiv.Perm (Fin n × Fin m)) (a : Fin n) (b : Fin m)
    (row : ∀ i j k, (σ (i,j)).1 = (σ (i,k)).1)
    (col : ∀ j i k, (σ (i,j)).2 = (σ (k,j)).2) : factored σ := by
  have hs : Function.Injective (fun i => (σ (i,b)).1) :=
    fun i k e => congrArg Prod.fst (σ.injective (Prod.ext e (col b i k)))
  have ht : Function.Injective (fun j => (σ (a,j)).2) :=
    fun j k e => congrArg Prod.snd (σ.injective (Prod.ext (row a j k) e))
  exact ⟨permOfInj _ hs, permOfInj _ ht, fun i j => Prod.ext (row i j b) (col j i a)⟩

/-- Row and column directions are opposite at every intersection, hence the same
    for all parallel fibres. Swapped directions force n = m. -/
theorem fibres_factor {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m) (g : Aut)
    (σ : Equiv.Perm (Fin n × Fin m)) (hs : ∀ u, g (pt u) = pt (σ u)) :
    factored σ ∨ ∃ h : n = m, factored
      (σ.trans (Equiv.prodComm _ _ |>.trans
        (Equiv.prodCongr (finCongr h.symm) (finCongr h)))) := by
  have h₁ := aligned_map hn hm g σ hs
  have h₂ := aligned_map hn hm g.symm σ.symm (fun u => by
    apply g.injective
    rw [g.apply_symm_apply, hs, σ.apply_symm_apply])
  let R (i : Fin n) := ∀ j k, (σ (i,j)).1 = (σ (i,k)).1
  let S (i : Fin n) := ∀ j k, (σ (i,j)).2 = (σ (i,k)).2
  let C (j : Fin m) := ∀ i k, (σ (i,j)).1 = (σ (k,j)).1
  let D (j : Fin m) := ∀ i k, (σ (i,j)).2 = (σ (k,j)).2
  have rows (i : Fin n) : R i ∨ S i :=
    uniform (fun j => σ (i,j)) (fun _ _ => h₁ _ _ (.inl rfl))
  have cols (j : Fin m) : C j ∨ D j :=
    uniform (fun i => σ (i,j)) (fun _ _ => h₁ _ _ (.inr rfl))
  have other {l : ℕ} (hl : 4 ≤ l) (x : Fin l) : ∃ y, x ≠ y := by
    by_cases h : x = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [h]; simp⟩
    · exact ⟨_, h⟩
  have cross (i : Fin n) (j : Fin m) : ¬ (R i ∧ C j) ∧ ¬ (S i ∧ D j) := by
    obtain ⟨k, hk⟩ := other hn i
    obtain ⟨l, hl⟩ := other hm j
    have ne : ¬ aligned (σ (i,l)) (σ (k,j)) := by
      intro he
      have hh := h₂ _ _ he
      rw [σ.symm_apply_apply, σ.symm_apply_apply] at hh
      exact hh.elim hk (Ne.symm hl)
    exact ⟨fun h => ne (.inl ((h.1 l j).trans (h.2 i k))),
      fun h => ne (.inr ((h.1 l j).trans (h.2 i k)))⟩
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin m := ⟨0, by omega⟩
  rcases rows a with ra | sa
  · have allD (j) := (cols j).resolve_left (fun c => (cross a j).1 ⟨ra,c⟩)
    have allR (i) := (rows i).resolve_right (fun s => (cross i b).2 ⟨s,allD b⟩)
    exact .inl (factor_grid σ a b allR allD)
  · have allC (j) := (cols j).resolve_right (fun d => (cross a j).2 ⟨sa,d⟩)
    have allS (i) := (rows i).resolve_left (fun r => (cross i b).1 ⟨r,allC b⟩)
    have f : Function.Injective (fun i => (σ (i,b)).2) :=
      fun i k e => congrArg Prod.fst (σ.injective (Prod.ext (allC b i k) e))
    have t : Function.Injective (fun j => (σ (a,j)).1) :=
      fun j k e => congrArg Prod.snd (σ.injective (Prod.ext e (sa j k)))
    have eq : n = m := Nat.le_antisymm
      (by simpa using Fintype.card_le_of_injective _ f)
      (by simpa using Fintype.card_le_of_injective _ t)
    subst m
    exact .inr ⟨rfl, factor_grid _ a b allS allC⟩

/-! ## Reconstruction from the Gram matrix -/

lemma gram_reproduce {n : ℕ} (hn : 3 ≤ n) (j : Fin n) (a : Fin 3) :
    (∑ i, vtil n i a * gram n i j) = (n : ℝ) * vtil n j a := by
  simp only [gram, mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ b, (if b = a then (n : ℝ) else 0) * vtil n j b := by
      refine sum_congr rfl fun b _ => ?_
      rw [← frame_one hn b a, mul_sum, sum_mul]
      exact sum_congr rfl fun i _ => by ring
    _ = _ := by simp

lemma reconstruct {n : ℕ} (hn : 3 ≤ n) (s : Equiv.Perm (Fin n))
    (h : ∀ i j, gram n (s i) (s j) = gram n i j) :
    ∃ R : Mat, ∀ j, R *ᵥ vtil n j = vtil n (s j) := by
  let R : Mat := Matrix.of fun a b => (∑ i, vtil n (s i) a * (wt n b * vtil n i b)) / n
  refine ⟨R, fun j => ?_⟩
  funext a
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  calc
    _ = (∑ i, vtil n (s i) a * gram n i j) / n := by
      simp only [mulVec, dotProduct, R, Matrix.of_apply, gram, mul_sum, sum_mul, div_eq_mul_inv]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      exact sum_congr rfl fun b _ => by ring
    _ = (∑ i, vtil n i a * gram n i (s j)) / n := by
      simp_rw [← h _ j]
      rw [Equiv.sum_comp s (fun i => vtil n i a * gram n i (s j))]
    _ = _ := by rw [gram_reproduce hn, mul_div_cancel_left₀ _ hn0]

def localMap (R S : Mat) : Mat →ₗ[ℝ] Mat where
  toFun X := R * X * Sᵀ
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp

lemma local_pt {n m : ℕ} (R S : Mat) (i : Fin n) (j : Fin m) :
    R * prodState n m i j * Sᵀ = vecMulVec (R *ᵥ vtil n i) (S *ᵥ vtil m j) := by
  rw [prodState, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

lemma lift_factors {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) (g : Mat →ₗ[ℝ] Mat)
    (s : Equiv.Perm (Fin n)) (t : Equiv.Perm (Fin m))
    (h : ∀ i j, g (prodState n m i j) = prodState n m (s i) (t j))
    (hg : ∀ i j k l, gram n (s i) (s k) * gram m (t j) (t l) =
      gram n i k * gram m j l) :
    ∃ R S : Mat, IsPolySym n R ∧ IsPolySym m S ∧ ∀ X, g X = R * X * Sᵀ := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin m := ⟨0, by omega⟩
  have ha (i k) : gram n (s i) (s k) = gram n i k := by
    have e := hg i b k b
    rw [gram_diag hm, gram_diag hm] at e
    linarith
  have hb (j l) : gram m (t j) (t l) = gram m j l := by
    have e := hg a j a l
    rw [gram_diag hn, gram_diag hn] at e
    linarith
  obtain ⟨R, hR⟩ := reconstruct hn s ha
  obtain ⟨S, hS⟩ := reconstruct hm t hb
  refine ⟨R,S,⟨s,hR⟩,⟨t,hS⟩, on_frame hn hm g (localMap R S) ?_⟩
  rintro ⟨i,j⟩
  change g (prodState n m i j) = R * prodState n m i j * Sᵀ
  rw [h, local_pt, hR, hS]
  rfl

/-- MAIN THEOREM. For n, m ≥ 4: a linear bijection g such that g and g⁻¹ send every
    pure product state into the maximal product is trivial. -/
theorem main (n m : ℕ) (hn : 4 ≤ n) (hm : 4 ≤ m)
    (g : Matrix (Fin 3) (Fin 3) ℝ ≃ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ)
    (hg : ∀ i j, g (prodState n m i j) ∈ maxProd n m)
    (hginv : ∀ i j, g.symm (prodState n m i j) ∈ maxProd n m) :
    IsTrivial n m g.toLinearMap := by
  have hn' : 3 ≤ n := by omega
  have hm' : 3 ≤ m := by omega
  obtain ⟨orth, σ, hs⟩ := blore hn' hm' g (fun u => hg u.1 u.2) (fun u => hginv u.1 u.2)
  have gram_eq (i : Fin n) (j : Fin m) (k : Fin n) (l : Fin m) :
      gram n (σ (i,j)).1 (σ (k,l)).1 * gram m (σ (i,j)).2 (σ (k,l)).2 =
        gram n i k * gram m j l := by
    have e := orth (pt (i,j)) (pt (k,l))
    rw [hs, hs, gram_pt, gram_pt] at e
    exact e
  rcases fibres_factor hn hm g σ hs with ⟨s,t,st⟩ | ⟨h,rev⟩
  · have hp (i j) : g (prodState n m i j) = prodState n m (s i) (t j) := by
      simpa only [st, pt] using hs (i,j)
    obtain ⟨R,S,hR,hS,e⟩ := lift_factors hn' hm' g.toLinearMap s t hp
      (fun i j k l => by simpa only [st] using gram_eq i j k l)
    exact ⟨R,S,hR,hS,.inl e⟩
  · subst m
    obtain ⟨s,t,st⟩ := rev
    have rev' (i j) : σ (i,j) = (t j, s i) := by
      have e : (σ (i,j)).swap = (s i,t j) := st i j
      exact congrArg Prod.swap e
    let T := (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) ℝ ℝ).toLinearMap
    have hp (i j) : (T.comp g.toLinearMap) (prodState n n i j) =
        prodState n n (s i) (t j) := by
      change (g (pt (i,j)))ᵀ = _
      rw [hs, rev', pt, prodState, transpose_vecMulVec]
      rfl
    obtain ⟨R,S,hR,hS,e⟩ := lift_factors hn' hn' (T.comp g.toLinearMap) s t hp
      (fun i j k l => by rw [mul_comm]; simpa only [rev'] using gram_eq i j k l)
    refine ⟨S,R,hS,hR,.inr ⟨rfl, fun X => ?_⟩⟩
    have he : (g X)ᵀ = R * X * Sᵀ := e X
    change g X = S * Xᵀ * Rᵀ
    simpa only [transpose_transpose, transpose_mul, Matrix.mul_assoc] using
      congrArg Matrix.transpose he

/-- COROLLARY (IQOQI Problem 42 / OQP F12 for polygons): every intermediate composite K
    (P ⊆ K ⊆ maxProd) has only trivial reversible maps. -/
theorem every_composite (n m : ℕ) (hn : 4 ≤ n) (hm : 4 ≤ m)
    (K : Set (Matrix (Fin 3) (Fin 3) ℝ))
    (hPK : ∀ i j, prodState n m i j ∈ K) (hKX : K ⊆ maxProd n m)
    (g : Matrix (Fin 3) (Fin 3) ℝ ≃ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ)
    (hgK : g '' K = K) :
    IsTrivial n m g.toLinearMap := by
  apply main n m hn hm g
  · intro i j
    apply hKX
    rw [← hgK]
    exact ⟨_, hPK i j, rfl⟩
  · intro i j
    apply hKX
    have hx : prodState n m i j ∈ g '' K := hgK.symm ▸ hPK i j
    obtain ⟨x,hx,e⟩ := hx
    rw [← e, g.symm_apply_apply]
    exact hx

/-! ## Negative control

On the triangle the projector u uᵀ / 3 selects exactly the first vertex.
Only there do we flip the sign of the last coordinate of the second factor. -/

def u : V := vtil 3 0

lemma u_eval (i : Fin 3) : u ⬝ᵥ vtil 3 i = if i = 0 then 3 else 0 := by
  have ht : tpar 3 = 2 := by norm_num [tpar, Real.cos_pi_div_three]
  have h : u ⬝ᵥ vtil 3 i = 1 + 2 * cos (ang 3 i) := by
    simp [u, dotProduct, Fin.sum_univ_succ, vtil, ang, ht]
    ring_nf
    norm_num
    ring
  rw [h]
  have e : cos (2 * π / 3) = -(1 / 2) := by
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, Real.cos_pi_div_three]
  fin_cases i
  · norm_num [ang]
  · norm_num [ang, e]
  · have ee : cos (2 * π * 2 / 3) = -(1 / 2) := by
      rw [show 2 * π * 2 / 3 = 2 * π - 2 * π / 3 by ring, cos_two_pi_sub, e]
    norm_num [ang, ee]

def reflV (v : V) : V := ![v 0, v 1, -v 2]

lemma refl_effect {m : ℕ} {f : V} (hf : IsEffect m f) : IsEffect m (reflV f) := by
  intro i
  have h : ∃ j : Fin m, reflV (vtil m i) = vtil m j := by
    by_cases hi : i.val = 0
    · exact ⟨i, by simp [vtil, reflV, hi]⟩
    let j : Fin m := ⟨m - i.val, by omega⟩
    have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have hj : ang m j = 2 * π - ang m i := by
      unfold ang j
      simp only [Nat.cast_sub i.isLt.le]
      field_simp
    refine ⟨j, ?_⟩
    have ht (k : Fin m) : vtil m k =
        ![1, √(tpar m) * cos (ang m k), √(tpar m) * sin (ang m k)] := rfl
    simp [ht, reflV, hj, cos_two_pi_sub, sin_two_pi_sub]
  obtain ⟨j,hj⟩ := h
  have eq : reflV f ⬝ᵥ vtil m i = f ⬝ᵥ reflV (vtil m i) := by
    simp [dotProduct, Fin.sum_univ_succ, reflV]
  rw [eq, hj]
  exact hf j

def coeff (X : Mat) : ℝ := (u ⬝ᵥ fun i => X i 2) / 3

def ctrl (X : Mat) : Mat :=
  Matrix.of fun i j => X i j - if j = 2 then 2 * coeff X * u i else 0

lemma ctrl_coeff (X : Mat) : coeff (ctrl X) = -coeff X := by
  have h : (fun i => ctrl X i 2) = (fun i => X i 2) - (2 * coeff X) • u := by
    funext i
    simp [ctrl]
  have hu : u ⬝ᵥ u = 3 := u_eval 0
  change (u ⬝ᵥ fun i => ctrl X i 2) / 3 = _
  rw [h, dotProduct_sub, dotProduct_smul, hu, smul_eq_mul]
  unfold coeff
  ring

lemma invol_ctrl (X : Mat) : ctrl (ctrl X) = X := by
  ext i j
  change ctrl X i j - (if j = 2 then 2 * coeff (ctrl X) * u i else 0) = _
  rw [ctrl_coeff]
  simp only [ctrl, of_apply]
  split <;> ring

def controlled : Aut where
  toFun := ctrl
  invFun := ctrl
  left_inv := invol_ctrl
  right_inv := invol_ctrl
  map_add' X Y := by
    ext i j
    simp [ctrl, coeff, dotProduct, Fin.sum_univ_succ]
    split <;> ring
  map_smul' c X := by
    ext i j
    simp [ctrl, coeff, dotProduct, Fin.sum_univ_succ]
    split <;> ring

def proj (e : V) : V := ((e ⬝ᵥ u) / 3) • u

lemma split_effect {e : V} (he : IsEffect 3 e) :
    IsEffect 3 (e - proj e) ∧ IsEffect 3 (proj e) := by
  have hp (i : Fin 3) : proj e ⬝ᵥ vtil 3 i = if i = 0 then e ⬝ᵥ u else 0 := by
    rw [proj, smul_dotProduct, smul_eq_mul, u_eval]
    split <;> ring
  constructor
  · intro i
    rw [sub_dotProduct, hp]
    split
    · next hi => subst i; exact sub_nonneg.mpr le_rfl
    · simpa using he i
  · intro i
    rw [hp]
    split
    · exact he 0
    · exact le_rfl

lemma ctrl_pair (e f : V) (X : Mat) :
    e ⬝ᵥ (ctrl X *ᵥ f) =
      (e - proj e) ⬝ᵥ (X *ᵥ f) + proj e ⬝ᵥ (X *ᵥ reflV f) := by
  rw [sub_dotProduct, proj, smul_dotProduct, smul_dotProduct]
  simp [mulVec, dotProduct, Fin.sum_univ_succ, ctrl, coeff, reflV]
  ring

lemma ctrl_max {m : ℕ} {X : Mat} (h : X ∈ maxProd 3 m) : ctrl X ∈ maxProd 3 m := by
  refine ⟨by simp [ctrl, h.1], fun e f he hf => ?_⟩
  rw [ctrl_pair]
  obtain ⟨h₁,h₂⟩ := split_effect he
  exact add_nonneg (h.2 _ _ h₁ hf) (h.2 _ _ h₂ (refl_effect hf))

lemma ctrl_not_local {m : ℕ} (hm : 4 ≤ m) : ¬ IsTrivial 3 m controlled.toLinearMap := by
  rintro ⟨R,S,⟨s,hs⟩,_,hl | ⟨he,_⟩⟩
  · let z : V := ![0,0,1]
    let M (i : Fin 3) := vecMulVec (vtil 3 i) z
    have same (i : Fin 3) : ctrl (M i) 0 2 = (S *ᵥ z) 2 := by
      have hh : ctrl (M i) = R * vecMulVec (vtil 3 i) z * Sᵀ := hl (M i)
      rw [hh, mul_vecMulVec, vecMulVec_mul, vecMul_transpose, hs, vecMulVec_apply,
        vzero, one_mul]
    have hc (i : Fin 3) : coeff (M i) = (if i = 0 then 3 else 0 : ℝ) / 3 := by
      simp only [coeff, M, vecMulVec_apply, show z 2 = 1 from rfl, mul_one, u_eval]
    have h := (same 0).trans (same 1).symm
    have he (i : Fin 3) : ctrl (M i) 0 2 = 1 - 2 * coeff (M i) := by
      simp [ctrl, show u 0 = 1 from rfl, M, z]
    rw [he, he, hc, hc] at h
    norm_num at h
  · omega

/-- NEGATIVE CONTROL: for the triangle (a classical trit) there is nontrivial dynamics
    preserving the maximal product. If the proof of the main theorem also "worked" for n = 3,
    something would be wrong. -/
theorem triangle_nontrivial (m : ℕ) (hm : 4 ≤ m) :
    ∃ g : Matrix (Fin 3) (Fin 3) ℝ ≃ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ,
      g '' maxProd 3 m = maxProd 3 m ∧ ¬ IsTrivial 3 m g.toLinearMap := by
  refine ⟨controlled, ?_, ctrl_not_local hm⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨X,hX,rfl⟩
    exact ctrl_max hX
  · intro X hX
    exact ⟨ctrl X, ctrl_max hX, invol_ctrl X⟩

end R42

#print axioms R42.main
#print axioms R42.every_composite
#print axioms R42.triangle_nontrivial
