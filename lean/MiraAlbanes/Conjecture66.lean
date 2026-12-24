import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-!
# Conjecture 6.6 of Mira-Albanés (arXiv:2612.29742): all roots are real

`avgDet G x` is the average of `det (x + i B)` over all labellings of the vertices of `G`, where `B` is the
skew-adjacency matrix of the labelling. `conjecture_6_6` says that every complex root of it is real.

The result was proved first by others (trureturing PR 46298 and Caleshu/math-conjectures, 21 December 2026).
This file formalizes the short proof in `notes/conjecture-6-6.md`:
* `sum_det_ne_zero`: for a Hermitian `K` on `V × L` and `x` not real, the sum over all maps `t : V → L` of the
  determinants `det (x + K[t])` is not zero;
* `sum_det_lower_bound`: that sum has absolute value at least `|L| ^ n * |Im x| ^ n`;
* for `K` built from comparisons in `Fin N`, the injective maps give the average over labellings and the other maps
  are negligible as `N → ∞`.
-/

open Matrix Polynomial Finset

namespace LabelAverage

/-- `z` is zero or lies in the open upper half-plane. -/
def UH0 (z : ℂ) : Prop := z = 0 ∨ 0 < z.im

section Determinant

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a Hermitian `K`, `det (1 + K diag y)` does not vanish when every `y i` is zero or in the
upper half-plane. -/
theorem det_one_add_mul_diagonal_ne_zero {K : Matrix ι ι ℂ} (hK : K.IsHermitian) {y : ι → ℂ}
    (hy : ∀ i, UH0 (y i)) : (1 + K * diagonal y).det ≠ 0 := by
  intro h0
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  set z : ι → ℂ := fun i => y i * w i with hz
  have hzw : diagonal y *ᵥ w = z := by
    ext i; simp [hz, mulVec_diagonal]
  have h1 : w = -(K *ᵥ z) := by
    have : w + K *ᵥ z = 0 := by
      rw [← hzw, mulVec_mulVec]
      simpa [add_mulVec] using hw
    exact eq_neg_of_add_eq_zero_left this
  have h2 : (star z ⬝ᵥ (K *ᵥ z)).im = 0 := by
    have hs : star (star z ⬝ᵥ (K *ᵥ z)) = star z ⬝ᵥ (K *ᵥ z) := by
      rw [← star_dotProduct, star_mulVec, hK.eq, ← dotProduct_mulVec]
    exact Complex.conj_eq_iff_im.mp hs
  have h3 : ∑ i, (y i).im * Complex.normSq (w i) = 0 := by
    have h4 : (star z ⬝ᵥ w).im = 0 := by
      conv_lhs => rw [h1]
      rw [dotProduct_neg, Complex.neg_im, h2, neg_zero]
    have h5 : (star z ⬝ᵥ w).im = -∑ i, (y i).im * Complex.normSq (w i) := by
      simp only [dotProduct, Pi.star_apply, hz, Complex.im_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Complex.normSq_apply]
      ring
    linarith
  have hnn : ∀ i ∈ univ, 0 ≤ (y i).im * Complex.normSq (w i) := fun i _ => by
    rcases hy i with h | h
    · simp [h]
    · exact mul_nonneg h.le (Complex.normSq_nonneg _)
  have h6 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h3
  have h7 : z = 0 := by
    ext i
    rcases hy i with h | h
    · simp [hz, h]
    · have := h6 i (mem_univ i)
      rcases mul_eq_zero.mp this with h8 | h8
      · exact absurd h8 h.ne'
      · simp [hz, Complex.normSq_eq_zero.mp h8]
  exact hw0 (by rw [h1, h7]; simp)

/-- `det (1 + K diag Y)` is affine in every entry of `Y`. -/
theorem det_expansion (K : Matrix ι ι ℂ) : ∃ c : Finset ι → ℂ, ∀ Y : ι → ℂ,
    (1 + K * diagonal Y).det = ∑ T, c T * ∏ i ∈ T, Y i := by
  let e : ι → ι → ℂ := fun j => (1 : Matrix ι ι ℂ) j
  let k : ι → ι → ℂ := fun j => Kᵀ j
  let D := (detRowAlternating : (ι → ℂ) [⋀^ι]→ₗ[ℂ] ℂ).toMultilinearMap
  refine ⟨fun T => D (T.piecewise k e), fun Y => ?_⟩
  have h : (1 + K * diagonal Y).det = D ((fun j => Y j • k j) + e) := by
    rw [← det_transpose]
    change _ = Matrix.det _
    congr 1
    ext i j
    simp [e, k, mul_comm, add_comm, one_apply, eq_comm]
  rw [h, D.map_add_univ]
  refine Finset.sum_congr rfl fun T _ => ?_
  have h2 : T.piecewise (fun j => Y j • k j) e =
      T.piecewise (fun j => Y j • (T.piecewise k e) j) (T.piecewise k e) := by
    ext j l
    by_cases hj : j ∈ T <;> simp [hj]
  rw [h2, D.map_piecewise_smul, smul_eq_mul, mul_comm]

end Determinant

/-- If a complex polynomial has no zero in `{0} ∪ ℍ`, neither has its affine part at `0`. -/
theorem affine_ne_zero {p : ℂ[X]} (hp : ∀ z, UH0 z → p.eval z ≠ 0) {z : ℂ} (hz : UH0 z) :
    p.coeff 0 + p.coeff 1 * z ≠ 0 := by
  have h00 : p.eval 0 ≠ 0 := hp 0 (Or.inl rfl)
  have hc0 : p.coeff 0 = p.eval 0 := coeff_zero_eq_eval_zero p
  rcases hz with hz | hz
  · simpa [hz, hc0] using h00
  intro h
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hc1 : p.coeff 1 = p.derivative.eval 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative]; simp
  have hs := (IsAlgClosed.splits p).eval_derivative_div_eval_of_ne_zero h00
  have h1 : p.derivative.eval 0 / p.eval 0 = -z⁻¹ := by
    rw [← hc1, ← hc0]
    have : p.coeff 0 ≠ 0 := hc0 ▸ h00
    field_simp
    linear_combination h
  rw [h1] at hs
  have h2 : (-z⁻¹).im > 0 := by
    rw [Complex.neg_im, Complex.inv_im]
    have := Complex.normSq_pos.mpr hz0
    rw [neg_div, neg_neg]; positivity
  have h3 : ((p.roots.map fun r => 1 / (0 - r)).sum).im ≤ 0 := by
    have key : ∀ s : Multiset ℂ, (∀ r ∈ s, r.im ≤ 0) →
        ((s.map fun r => 1 / (0 - r)).sum).im ≤ 0 := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        intro hs
        rw [Multiset.map_cons, Multiset.sum_cons, Complex.add_im]
        have ha := hs a (Multiset.mem_cons_self a s)
        have hs' := ih fun r hr => hs r (Multiset.mem_cons_of_mem hr)
        have : (1 / (0 - a)).im ≤ 0 := by
          rw [zero_sub, one_div, Complex.inv_im, Complex.neg_im, neg_neg]
          exact div_nonpos_of_nonpos_of_nonneg ha (Complex.normSq_nonneg _)
        linarith
    refine key _ fun r hr => ?_
    by_contra hr'
    exact hp r (Or.inr (not_le.mp hr')) (isRoot_of_mem_roots hr)
  rw [← hs] at h3
  linarith

section Averaging

variable {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]

/-- Diagonal variables on `V × L`: a vertex in `W` keeps `y v` only on the copy `t v`; a vertex outside
`W` has `y v` on all its copies. -/
def slot (W : Finset V) (t : V → L) (y : V → ℂ) : V × L → ℂ :=
  fun i => if i.1 ∈ W then (if i.2 = t i.1 then y i.1 else 0) else y i.1

theorem sum_sum_update (v : V) (g : (V → L) → ℂ) :
    ∑ t : V → L, ∑ s : L, g (Function.update t v s) = Fintype.card L * ∑ t, g t := by
  let f : (V → L) × L → (V → L) × L := fun x => (Function.update x.1 v x.2, x.1 v)
  have hf : Function.Involutive f := by
    rintro ⟨t, s⟩
    simp [f]
  have h1 : ∑ x : (V → L) × L, g (Function.update x.1 v x.2) = ∑ x : (V → L) × L, g x.1 :=
    Equiv.sum_comp hf.toPerm (fun x => g x.1)
  rw [← Fintype.sum_prod_type' (f := fun t s => g (Function.update t v s)), h1,
    Fintype.sum_prod_type' (f := fun t (_ : L) => g t)]
  simp [Finset.mul_sum]

/-- Sum over the copies of one block. -/
theorem block_sum (v : V) (T : Finset (V × L)) (a : ℂ) :
    ∑ s : L, ∏ i ∈ T with i.1 = v, (if i.2 = s then a else 0) =
      (if #{i ∈ T | i.1 = v} = 0 then (Fintype.card L : ℂ) else 0) +
        (if #{i ∈ T | i.1 = v} = 1 then a else 0) := by
  set U := T.filter fun i => i.1 = v with hU
  have hUv : ∀ i ∈ U, i.1 = v := fun i hi => (Finset.mem_filter.mp hi).2
  rcases Nat.lt_or_ge 1 #U with h2 | h1
  · obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp h2
    have hne : i.2 ≠ j.2 := fun h => hij (Prod.ext ((hUv i hi).trans (hUv j hj).symm) h)
    rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : i.2 = s
    · exact Finset.prod_eq_zero hj (ite_eq_right fun h => hne (hs.trans h.symm))
    · exact Finset.prod_eq_zero hi (ite_eq_right hs)
  · rcases Nat.eq_zero_or_pos #U with h0 | hpos
    · rw [Finset.card_eq_zero.mp h0]; simp
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (le_antisymm h1 hpos)
      rw [hi]; simp

/-- The averaging step, repeated over the vertices of `W`. -/
theorem sum_slot_ne_zero [Nonempty L] {K : Matrix (V × L) (V × L) ℂ} (hK : K.IsHermitian)
    (W : Finset V) : ∀ y : V → ℂ, (∀ v, UH0 (y v)) →
      ∑ t : V → L, (1 + K * diagonal (slot W t y)).det ≠ 0 := by
  obtain ⟨c, hc⟩ := det_expansion K
  have hL : (Fintype.card L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  induction W using Finset.induction_on with
  | empty =>
    intro y hy
    have h : ∀ t : V → L, slot ∅ t y = fun i => y i.1 := fun t => by ext i; simp [slot]
    simp only [h, Finset.sum_const, nsmul_eq_mul]
    refine mul_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr Finset.univ_nonempty)) ?_
    exact det_one_add_mul_diagonal_ne_zero hK fun i => hy i.1
  | insert v W hv ih =>
    intro y hy
    let A : (V → L) → Finset (V × L) → ℂ := fun t T =>
      c T * ∏ i ∈ T with ¬ i.1 = v, slot W t y i
    let p : ℂ[X] := ∑ t : V → L, ∑ T : Finset (V × L), C (A t T) * X ^ #{i ∈ T | i.1 = v}
    have hp : ∀ z, p.eval z =
        ∑ t : V → L, (1 + K * diagonal (slot W t (Function.update y v z))).det := by
      intro z
      simp only [p, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, hc]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun T _ => ?_
      rw [← Finset.prod_filter_mul_prod_filter_not T (fun i => i.1 = v)]
      have h1 : ∏ i ∈ T with i.1 = v, slot W t (Function.update y v z) i =
          z ^ #{i ∈ T | i.1 = v} := by
        rw [← Finset.prod_const]
        refine Finset.prod_congr rfl fun i hi => ?_
        have := (Finset.mem_filter.mp hi).2
        simp [slot, this, hv]
      have h2 : ∏ i ∈ T with ¬ i.1 = v, slot W t (Function.update y v z) i =
          ∏ i ∈ T with ¬ i.1 = v, slot W t y i := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have := (Finset.mem_filter.mp hi).2
        simp [slot, Function.update_of_ne this]
      rw [h1, h2]; simp only [A]; ring
    have hp0 : ∀ z, UH0 z → p.eval z ≠ 0 := by
      intro z hz
      rw [hp]
      refine ih _ fun u => ?_
      by_cases hu : u = v
      · subst hu; simpa using hz
      · simpa [Function.update_of_ne hu] using hy u
    have hcoeff : ∀ m, p.coeff m =
        ∑ t : V → L, ∑ T : Finset (V × L), if #{i ∈ T | i.1 = v} = m then A t T else 0 := by
      intro m
      simp only [p, finsetSum_coeff, coeff_C_mul_X_pow]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun T _ => ?_
      simp only [eq_comm]
    have key : (Fintype.card L : ℂ) *
        ∑ t : V → L, (1 + K * diagonal (slot (insert v W) t y)).det =
          Fintype.card L * p.coeff 0 + p.coeff 1 * y v := by
      rw [← sum_sum_update v, hcoeff, hcoeff, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [hc]
      rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun T _ => ?_
      have h3 : ∀ s : L, c T * ∏ i ∈ T, slot (insert v W) (Function.update t v s) y i =
          A t T * ∏ i ∈ T with i.1 = v, (if i.2 = s then y v else 0) := by
        intro s
        rw [← Finset.prod_filter_mul_prod_filter_not T (fun i => i.1 = v)]
        have h1 : ∏ i ∈ T with i.1 = v, slot (insert v W) (Function.update t v s) y i =
            ∏ i ∈ T with i.1 = v, (if i.2 = s then y v else 0) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have := (Finset.mem_filter.mp hi).2
          simp [slot, this]
        have h2 : ∏ i ∈ T with ¬ i.1 = v, slot (insert v W) (Function.update t v s) y i =
            ∏ i ∈ T with ¬ i.1 = v, slot W t y i := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have := (Finset.mem_filter.mp hi).2
          simp [slot, Finset.mem_insert, this, Function.update_of_ne this]
        rw [h1, h2]; simp only [A]; ring
      simp only [h3]
      rw [← Finset.mul_sum, block_sum]
      split_ifs <;> first | omega | ring
    intro h0
    rw [h0, mul_zero] at key
    have hz : UH0 (y v / Fintype.card L) := by
      rcases hy v with h | h
      · left; simp [h]
      · right
        rw [Complex.div_natCast_im]
        exact div_pos h (Nat.cast_pos.mpr Fintype.card_pos)
    refine affine_ne_zero hp0 hz ?_
    field_simp
    linear_combination -key

/-- The principal submatrix of `K` selected by one copy `t v` of every vertex. -/
def pick (K : Matrix (V × L) (V × L) ℂ) (t : V → L) : Matrix V V ℂ :=
  fun u v => K (u, t u) (v, t v)

theorem det_slot_univ (K : Matrix (V × L) (V × L) ℂ) (t : V → L) (y : V → ℂ) :
    (1 + K * diagonal (slot univ t y)).det = (1 + pick K t * diagonal y).det := by
  let A : Matrix (V × L) V ℂ := fun i v => K i (v, t v) * y v
  let B : Matrix V (V × L) ℂ := fun v i => if i = (v, t v) then 1 else 0
  have h1 : K * diagonal (slot univ t y) = A * B := by
    ext i ⟨v, s⟩
    rw [mul_diagonal, Matrix.mul_apply, Finset.sum_eq_single v]
    · by_cases hs : s = t v
      · subst hs; simp [slot, A, B]
      · simp [slot, B, hs]
    · intro u _ hu
      simp [B, Ne.symm hu]
    · simp
  have h2 : pick K t * diagonal y = B * A := by
    ext u v
    rw [mul_diagonal, Matrix.mul_apply, Finset.sum_eq_single (u, t u)]
    · simp [pick, A, B]
    · intro i _ hi
      simp [B, hi]
    · simp
  rw [h1, h2, det_one_add_mul_comm]

/-- General theorem: for a Hermitian matrix on `V × L`, the sum over all choices `t : V → L` of
`det (x + K[t])` has no nonreal zero. -/
theorem sum_det_ne_zero [Nonempty L] {K : Matrix (V × L) (V × L) ℂ} (hK : K.IsHermitian) {x : ℂ}
    (hx : x.im ≠ 0) : ∑ t : V → L, (x • (1 : Matrix V V ℂ) + pick K t).det ≠ 0 := by
  have low : ∀ x : ℂ, x.im < 0 → ∑ t : V → L, (x • (1 : Matrix V V ℂ) + pick K t).det ≠ 0 := by
    intro x hx
    have hx0 : x ≠ 0 := fun h => by simp [h] at hx
    have hy : UH0 x⁻¹ := by
      right
      rw [Complex.inv_im]
      exact div_pos (neg_pos.mpr hx) (Complex.normSq_pos.mpr hx0)
    have h := sum_slot_ne_zero hK univ (fun _ => x⁻¹) fun _ => hy
    have h1 : ∀ t : V → L, (1 + K * diagonal (slot univ t fun _ => x⁻¹)).det =
        x⁻¹ ^ Fintype.card V * (x • (1 : Matrix V V ℂ) + pick K t).det := by
      intro t
      rw [det_slot_univ, ← det_smul]
      congr 1
      ext u v
      simp only [Matrix.add_apply, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
      field_simp
    simp only [h1, ← Finset.mul_sum] at h
    exact right_ne_zero_of_mul h
  rcases lt_or_gt_of_ne hx with h | h
  · exact low x h
  · have h1 := low (star x) (by simpa using h)
    intro h0
    apply h1
    have h2 := congrArg star h0
    rw [star_sum, star_zero] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← det_conjTranspose]
    congr 1
    ext u v
    have := congrFun (congrFun hK (u, t u)) (v, t v)
    simp only [conjTranspose_apply] at this
    simp [pick, Matrix.one_apply, this, eq_comm, apply_ite]

end Averaging

section LowerBound

theorem prod_lower_bound (x : ℂ) : ∀ s : Multiset ℂ, (∀ r ∈ s, r.im = 0) →
    |x.im| ^ s.card ≤ ‖(s.map fun r => x - r).prod‖ := by
  intro s
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    intro hs
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ', norm_mul]
    have ha : |x.im| ≤ ‖x - a‖ := by
      have := Complex.abs_im_le_norm (x - a)
      simpa [Complex.sub_im, hs a (Multiset.mem_cons_self a s)] using this
    exact mul_le_mul ha (ih fun r hr => hs r (Multiset.mem_cons_of_mem hr))
      (by positivity) (norm_nonneg _)

variable {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]

theorem sum_det_lower_bound [Nonempty L] {K : Matrix (V × L) (V × L) ℂ} (hK : K.IsHermitian)
    (x : ℂ) : (Fintype.card L : ℝ) ^ Fintype.card V * |x.im| ^ Fintype.card V ≤
      ‖∑ t : V → L, (x • (1 : Matrix V V ℂ) + pick K t).det‖ := by
  let p : ℂ[X] := ∑ t : V → L, (-pick K t).charpoly
  have hp : ∀ z : ℂ, p.eval z = ∑ t : V → L, (z • (1 : Matrix V V ℂ) + pick K t).det := by
    intro z
    simp only [p, eval_finsetSum, eval_charpoly]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [sub_neg_eq_add, scalar_apply, smul_one_eq_diagonal]
  have hc : p.coeff (Fintype.card V) = (Fintype.card L : ℂ) ^ Fintype.card V := by
    have h1 : ∀ t : V → L, (-pick K t).charpoly.coeff (Fintype.card V) = 1 := by
      intro t
      have h := charpoly_monic (-pick K t)
      rw [Monic, leadingCoeff, charpoly_natDegree_eq_dim] at h
      exact h
    simp [p, finsetSum_coeff, h1]
  have hcne : p.coeff (Fintype.card V) ≠ 0 := by
    rw [hc]; exact pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hdeg : p.natDegree = Fintype.card V := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero hcne)
    refine natDegree_sum_le_of_forall_le _ _ fun t _ => ?_
    rw [charpoly_natDegree_eq_dim]
  have hp0 : p ≠ 0 := fun h => hcne (by simp [h])
  have hs := IsAlgClosed.splits p
  have hroots : ∀ r ∈ p.roots, r.im = 0 := by
    intro r hr
    by_contra him
    exact sum_det_ne_zero hK him ((hp r).symm.trans (isRoot_of_mem_roots hr))
  have hcard : p.roots.card = Fintype.card V := by
    rw [← hdeg]; exact hs.natDegree_eq_card_roots.symm
  have hlead : p.leadingCoeff = (Fintype.card L : ℂ) ^ Fintype.card V := by
    rw [leadingCoeff, hdeg, hc]
  rw [← hp, hs.eval_eq_prod_roots, hlead, norm_mul]
  have h1 := prod_lower_bound x p.roots hroots
  rw [hcard] at h1
  have h2 : ‖(Fintype.card L : ℂ) ^ Fintype.card V‖ = (Fintype.card L : ℝ) ^ Fintype.card V := by
    simp
  rw [h2]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

end LowerBound

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The skew-adjacency matrix of `G` for a labelling `l`: on an edge `uv` it is `1` if `l u < l v`
and `-1` if `l v < l u` (and `0` for a tie, which cannot happen for an injective `l`). -/
def skewAdj {α : Type*} [LinearOrder α] (l : V → α) : Matrix V V ℂ := fun u v =>
  if G.Adj u v then (if l u < l v then 1 else if l v < l u then -1 else 0) else 0

/-- The average of `det (x + i B)` over all labellings `V ≃ Fin n` of the vertices. -/
noncomputable def avgDet (x : ℂ) : ℂ :=
  ((Fintype.card V).factorial : ℂ)⁻¹ *
    ∑ l : V ≃ Fin (Fintype.card V), (x • (1 : Matrix V V ℂ) + Complex.I • skewAdj G l).det

/-- One summand, for an arbitrary (not necessarily injective) labelling. -/
noncomputable def term {α : Type*} [LinearOrder α] (x : ℂ) (l : V → α) : ℂ :=
  (x • (1 : Matrix V V ℂ) + Complex.I • skewAdj G l).det

/-- The Hermitian matrix on `V × Fin N` whose picks are the matrices `i B`. -/
def kernel (N : ℕ) : Matrix (V × Fin N) (V × Fin N) ℂ := fun i j =>
  Complex.I * if G.Adj i.1 j.1 then (if i.2 < j.2 then 1 else if j.2 < i.2 then -1 else 0) else 0

theorem kernel_isHermitian (N : ℕ) : (kernel G N).IsHermitian := by
  ext ⟨u, s⟩ ⟨v, t⟩
  simp only [conjTranspose_apply, kernel, G.adj_comm v u]
  by_cases h : G.Adj u v
  · rcases lt_trichotomy s t with h1 | h1 | h1
    · simp [h, h1, h1.not_gt]
    · simp [h1]
    · simp [h, h1, h1.not_gt]
  · simp [h]

theorem pick_kernel (N : ℕ) (t : V → Fin N) :
    pick (kernel G N) t = Complex.I • skewAdj G t := by
  ext u v
  simp [pick, kernel, skewAdj]

theorem term_bound {α : Type*} [LinearOrder α] (x : ℂ) (l : V → α) :
    ‖term G x l‖ ≤ (Fintype.card V).factorial * (‖x‖ + 1) ^ Fintype.card V := by
  have h : ∀ u v, (NormedField.toAbsoluteValue ℂ)
      ((x • (1 : Matrix V V ℂ) + Complex.I • skewAdj G l) u v) ≤ ‖x‖ + 1 := by
    intro u v
    change ‖x • (1 : Matrix V V ℂ) u v + Complex.I • skewAdj G l u v‖ ≤ _
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Matrix.one_apply]
      split_ifs <;> simp
    · rw [norm_smul, Complex.norm_I, one_mul, skewAdj]
      split_ifs <;> simp
  have := Matrix.det_le h
  simpa [nsmul_eq_mul, term] using this

/-- An injective map into a linear order has the same comparisons as a labelling `V ≃ Fin n`. -/
theorem exists_rank {N : ℕ} {t : V → Fin N} (ht : Function.Injective t) :
    ∃ e : V ≃ Fin (Fintype.card V), ∀ u v, e u < e v ↔ t u < t v := by
  let S : Finset (Fin N) := univ.image t
  have hS : S.card = Fintype.card V := by
    rw [Finset.card_image_of_injective _ ht, Finset.card_univ]
  let o := S.orderIsoOfFin hS
  let f : V → Fin (Fintype.card V) := fun v => o.symm ⟨t v, Finset.mem_image_of_mem t (mem_univ v)⟩
  have hf : ∀ u v, f u < f v ↔ t u < t v := fun u v => by
    simp only [f, OrderIso.lt_iff_lt, Subtype.mk_lt_mk]
  have hinj : Function.Injective f := fun u v h => by
    have := o.symm.injective h
    exact ht (by simpa using this)
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp⟩
  exact ⟨Equiv.ofBijective f hbij, hf⟩

theorem term_congr {α β : Type*} [LinearOrder α] [LinearOrder β] (x : ℂ) {l : V → α} {m : V → β}
    (h : ∀ u v, l u < l v ↔ m u < m v) : term G x l = term G x m := by
  have : skewAdj G l = skewAdj G m := by
    ext u v; simp only [skewAdj, h]
  rw [term, term, this]

/-- If the sum over all labellings vanishes, so does the sum over all injective maps. -/
theorem sum_injective_eq_zero {x : ℂ}
    (h : ∑ l : V ≃ Fin (Fintype.card V), term G x l = 0) (N : ℕ) :
    ∑ t : V → Fin N with Function.Injective t, term G x t = 0 := by
  have h1 : ∀ σ : Equiv.Perm V, ∑ t : V → Fin N with Function.Injective t, term G x (t ∘ σ) =
      ∑ t : V → Fin N with Function.Injective t, term G x t := by
    intro σ
    refine Finset.sum_nbij' (fun t => t ∘ σ) (fun t => t ∘ σ.symm) ?_ ?_ ?_ ?_ ?_
    · intro t ht; simpa using (Finset.mem_filter.mp ht).2.comp σ.injective
    · intro t ht; simpa using (Finset.mem_filter.mp ht).2.comp σ.symm.injective
    · intro t _; ext v; simp
    · intro t _; ext v; simp
    · intro t _; rfl
  have h2 : ∀ t : V → Fin N, Function.Injective t →
      ∑ σ : Equiv.Perm V, term G x (t ∘ σ) = 0 := by
    intro t ht
    obtain ⟨e, he⟩ := exists_rank ht
    rw [← h]
    let E : Equiv.Perm V ≃ (V ≃ Fin (Fintype.card V)) :=
      ⟨fun σ => σ.trans e, fun l => l.trans e.symm, fun σ => by ext; simp, fun l => by ext; simp⟩
    refine Fintype.sum_equiv E _ _ fun σ => ?_
    exact term_congr G x fun u v => (he (σ u) (σ v)).symm
  have h3 : ∑ σ : Equiv.Perm V, ∑ t : V → Fin N with Function.Injective t, term G x (t ∘ σ) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun t ht => h2 t (Finset.mem_filter.mp ht).2
  simp only [h1, Finset.sum_const, nsmul_eq_mul] at h3
  exact (mul_eq_zero.mp h3).resolve_left
    (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr Finset.univ_nonempty))

theorem card_not_injective (N : ℕ) :
    (#{t : V → Fin N | ¬ Function.Injective t} : ℝ) =
      (N : ℝ) ^ Fintype.card V - (N.descFactorial (Fintype.card V) : ℝ) := by
  have h1 : #{t : V → Fin N | Function.Injective t} = N.descFactorial (Fintype.card V) := by
    rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding V (Fin N)),
      Fintype.card_embedding_eq, Fintype.card_fin]
  have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (V → Fin N)))
    (fun t => Function.Injective t)
  rw [h1, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h2
  have h3 : ((N.descFactorial (Fintype.card V) : ℝ)) +
      (#{t : V → Fin N | ¬ Function.Injective t} : ℝ) = (N : ℝ) ^ Fintype.card V := by
    exact_mod_cast h2
  linarith

/-- **Conjecture 6.6 of Mira-Albanés** (arXiv:2612.29742): the average over all labellings of
`det (x I + i B)` has only real zeros. -/
theorem conjecture_6_6 (x : ℂ) (hx : avgDet G x = 0) : x.im = 0 := by
  set n := Fintype.card V with hn
  set M : ℝ := n.factorial * (‖x‖ + 1) ^ n with hM
  have h0 : ∑ l : V ≃ Fin (Fintype.card V), term G x l = 0 := by
    have := (mul_eq_zero.mp hx).resolve_left
      (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
    exact this
  have key : ∀ N : ℕ, 1 ≤ N →
      |x.im| ^ n ≤ M * (1 - (N.descFactorial n : ℝ) / (N : ℝ) ^ n) := by
    intro N hN
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    have hNpos : (0 : ℝ) < (N : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hN) n
    have h1 := sum_det_lower_bound (kernel_isHermitian G N) x
    simp only [pick_kernel, Fintype.card_fin] at h1
    have h2 : ∑ t : V → Fin N, term G x t =
        ∑ t : V → Fin N with ¬ Function.Injective t, term G x t := by
      rw [← Finset.sum_filter_add_sum_filter_not univ fun t : V → Fin N => Function.Injective t,
        sum_injective_eq_zero G h0 N, zero_add]
    have h3 : ‖∑ t : V → Fin N, term G x t‖ ≤ ((N : ℝ) ^ n - N.descFactorial n) * M := by
      rw [h2, ← card_not_injective]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ M fun t _ => ?_).trans ?_)
      · exact term_bound G x t
      · rw [nsmul_eq_mul]
    have h4 : (N : ℝ) ^ n * |x.im| ^ n ≤ ((N : ℝ) ^ n - N.descFactorial n) * M := h1.trans h3
    have h5 : M * (1 - (N.descFactorial n : ℝ) / (N : ℝ) ^ n) =
        ((N : ℝ) ^ n - N.descFactorial n) * M / (N : ℝ) ^ n := by
      field_simp
    rw [h5, le_div_iff₀ hNpos, mul_comm]
    exact h4
  have hlim : Filter.Tendsto (fun N : ℕ => M * (1 - (N.descFactorial n : ℝ) / (N : ℝ) ^ n))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun N : ℕ => (N.descFactorial n : ℝ) / (N : ℝ) ^ n)
        Filter.atTop (nhds 1) := by
      have h := isEquivalent_descFactorial n
      refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp h
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
    have h2 := (h1.const_sub 1).const_mul M
    simpa using h2
  have hle : |x.im| ^ n ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN using key N hN
  by_contra him
  exact absurd hle (not_le.mpr (pow_pos (abs_pos.mpr him) n))

end Graph

end LabelAverage
