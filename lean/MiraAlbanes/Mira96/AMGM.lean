import MiraAlbanes.Mira96.Moments

/-!
# The two moments as real identities, and the inequality between the means
-/

open Matrix Finset Module Polynomial

namespace LabelAverage.Mira96

theorem card_erase_base (u : Base) : ((univ : Finset Base).erase u).card = 11 := by
  rw [card_erase_of_mem (mem_univ u), card_univ, card_base]

theorem prod_erase_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → ℝ) (hb : ∀ i, b i ≠ 0)
    (u : ι) : ∏ v ∈ univ.erase u, b v = (∏ v, b v) / b u := by
  rw [eq_div_iff (hb u), Finset.prod_erase_mul _ _ (mem_univ u)]

theorem sum_prod_erase {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → ℝ) (hb : ∀ i, b i ≠ 0) :
    ∑ u, ∏ v ∈ univ.erase u, b v = (∏ v, b v) * ∑ u, 1 / b u := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [prod_erase_eq b hb u]; ring

theorem deriv_formula (c : Base → ℝ) :
    ∑ u, (∏ v ∈ univ.erase u, -c v) * (2 - c u) =
      -(2 * ∑ u, ∏ v ∈ univ.erase u, c v) + 12 * ∏ v, c v := by
  have e : ∀ u : Base, (∏ v ∈ univ.erase u, -c v) * (2 - c u) =
      -(2 * ∏ v ∈ univ.erase u, c v) + ∏ v, c v := by
    intro u
    rw [Finset.prod_neg, card_erase_base, ← Finset.prod_erase_mul _ _ (mem_univ u)]
    ring
  rw [Finset.sum_congr rfl fun u _ => e u, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← Finset.mul_sum, Finset.sum_const, card_univ, card_base, nsmul_eq_mul]
  push_cast
  ring

/-- The real content of `moments`. -/
theorem real_moments {b b0 : Base → ℝ} (hb : ∀ u, 0 < b u) (hb0 : ∀ u, 0 < b0 u)
    (h1 : fc b 1 = fc b0 1)
    (h2 : ∑ u, (∏ v ∈ univ.erase u, -b v) * (2 - b u) =
      ∑ u, (∏ v ∈ univ.erase u, -b0 v) * (2 - b0 u)) :
    ∏ u, b u = ∏ u, b0 u ∧ ∑ u, 1 / b u = ∑ u, 1 / b0 u := by
  rw [fc_one, fc_one, Finset.prod_neg, Finset.prod_neg] at h1
  have hp : ∏ u, b u = ∏ u, b0 u := mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) h1
  refine ⟨hp, ?_⟩
  rw [deriv_formula, deriv_formula, hp] at h2
  have he : ∑ u, ∏ v ∈ univ.erase u, b v = ∑ u, ∏ v ∈ univ.erase u, b0 v := by linarith
  rw [sum_prod_erase b (fun u => (hb u).ne'), sum_prod_erase b0 (fun u => (hb0 u).ne'), hp] at he
  have hP : ∏ u, b0 u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u _ => (hb0 u).ne'
  exact mul_left_cancel₀ hP he

theorem prod_arms : ∏ u : Base, (arms u : ℝ) = 3 ^ 6 * 4 ^ 6 := by
  rw [Fintype.prod_sum_type]
  simp only [arms, Sum.elim_inl, Sum.elim_inr, prod_const, card_univ, Fintype.card_fin, card_centres]
  norm_num

theorem sum_inv_arms : ∑ u : Base, 1 / (arms u : ℝ) = 7 / 2 := by
  rw [Fintype.sum_sum_type]
  simp only [arms, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, Fintype.card_fin, card_centres,
    nsmul_eq_mul]
  norm_num

/-- **Inequality between the means.** If five of twelve positive numbers with these moments are `4`,
then all of them are at most `4`. -/
theorem le_four {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → ℝ) (hb : ∀ i, 0 < b i)
    (S : Finset ι) (hS : ∀ i ∈ S, b i = 4) (hSc : S.card = 5) (hι : Fintype.card ι = 12)
    (hp : ∏ i, b i = 3 ^ 6 * 4 ^ 6) (hs : ∑ i, 1 / b i = 7 / 2) (w : ι) : b w ≤ 4 := by
  by_cases hw : w ∈ S
  · rw [hS w hw]
  set T := univ \ S with hT
  have hwT : w ∈ T := by simp [hT, hw]
  have hTc : T.card = 7 := by rw [hT, card_sdiff_of_subset (subset_univ S), card_univ, hι, hSc]
  have hpS : ∏ i ∈ S, b i = 4 ^ 5 := by rw [Finset.prod_congr rfl hS, prod_const, hSc]
  have hsS : ∑ i ∈ S, 1 / b i = 5 / 4 := by
    rw [Finset.sum_congr rfl fun i hi => by rw [hS i hi], sum_const, hSc]; norm_num
  have hpT : ∏ i ∈ T, b i = 3 ^ 6 * 4 := by
    have := Finset.prod_sdiff (subset_univ S) (f := b)
    rw [hpS, hp] at this
    norm_num at this ⊢
    linarith
  have hsT : ∑ i ∈ T, 1 / b i = 9 / 4 := by
    have := Finset.sum_sdiff (subset_univ S) (f := fun i => 1 / b i)
    rw [hsS, hs] at this
    linarith
  set a : ι → ℝ := fun i => 3 / b i with ha_def
  have ha : ∀ i, 0 < a i := fun i => div_pos (by norm_num) (hb i)
  have hpa : ∏ i ∈ T, a i = 3 / 4 := by
    rw [ha_def, Finset.prod_div_distrib, prod_const, hTc, hpT]; norm_num
  have hsa : ∑ i ∈ T, a i = 27 / 4 := by
    have : ∑ i ∈ T, a i = 3 * ∑ i ∈ T, 1 / b i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; simp only [ha_def]; ring
    rw [this, hsT]; norm_num
  have hlog : ∑ i ∈ T, Real.log (a i) = Real.log (3 / 4) := by
    rw [← Real.log_prod (fun i _ => (ha i).ne'), hpa]
  rw [← Finset.add_sum_erase T _ hwT] at hlog
  have hsum_le : ∑ i ∈ T.erase w, Real.log (a i) ≤ ∑ i ∈ T.erase w, (a i - 1) :=
    Finset.sum_le_sum fun i _ => Real.log_le_sub_one_of_pos (ha i)
  have hw4 : Real.log (4 * a w / 3) ≤ 4 * a w / 3 - 1 :=
    Real.log_le_sub_one_of_pos (by have := ha w; positivity)
  have hlog4 : Real.log (4 * a w / 3) = Real.log (a w) - Real.log (3 / 4) := by
    rw [show 4 * a w / 3 = a w / (3 / 4) by ring, Real.log_div (ha w).ne' (by norm_num)]
  have hsa' : ∑ i ∈ T.erase w, (a i - 1) = (27 / 4 - a w) - 6 := by
    have h1 := Finset.add_sum_erase T a hwT
    rw [Finset.sum_sub_distrib, sum_const, card_erase_of_mem hwT, hTc]
    norm_num
    linarith
  have key : 0 ≤ a w / 3 - 1 / 4 := by linarith
  have hbw := hb w
  have h3 : 3 / 4 ≤ 3 / b w := by simp only [ha_def] at key; linarith
  rw [le_div_iff₀ hbw] at h3
  linarith

/-- If all six centres have the value `4`, the cycle values are `3`. -/
theorem cycle_three {b : Base → ℝ} (hb : ∀ u, 0 < b u) (hc : ∀ c, b (Sum.inr c) = 4)
    (hp : ∏ u, b u = 3 ^ 6 * 4 ^ 6) (hs : ∑ u, 1 / b u = 7 / 2) (v : Fin 6) :
    b (Sum.inl v) = 3 := by
  have hpc : ∏ c, b (Sum.inr c) = 4 ^ 6 := by
    simp only [hc]; rw [prod_const, card_univ, card_centres]
  have hsc : ∑ c, 1 / b (Sum.inr c) = 3 / 2 := by
    simp only [hc]; rw [sum_const, card_univ, card_centres, nsmul_eq_mul]; norm_num
  rw [Fintype.prod_sum_type, hpc] at hp
  rw [Fintype.sum_sum_type, hsc] at hs
  have hp' : ∏ v, b (Sum.inl v) = 3 ^ 6 := mul_right_cancel₀ (pow_ne_zero 6 (by norm_num)) hp
  have hs' : ∑ v, 1 / b (Sum.inl v) = 2 := by linarith
  have h6 := eq_one_of_prod_sum (a := fun v => 3 / b (Sum.inl v))
    (fun v => div_pos (by norm_num) (hb _))
    (by rw [Finset.prod_div_distrib, prod_const, card_univ, Fintype.card_fin, hp']; norm_num)
    (by
      have : ∑ v, 3 / b (Sum.inl v) = 3 * ∑ v, 1 / b (Sum.inl v) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
      rw [this, hs']; norm_num) v
  have := hb (Sum.inl v)
  rw [div_eq_one_iff_eq this.ne'] at h6
  linarith

end LabelAverage.Mira96
