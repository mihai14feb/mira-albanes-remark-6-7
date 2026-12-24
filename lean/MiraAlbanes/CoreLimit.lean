import MiraAlbanes.CoreDet
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Finset Filter Topology

namespace LabelAverage

/-- Equality case of the inequality between the means, for product one. -/
theorem eq_one_of_prod_sum {a : Fin 6 → ℝ} (ha : ∀ v, 0 < a v) (hp : ∏ v, a v = 1)
    (hs : ∑ v, a v = 6) (v : Fin 6) : a v = 1 := by
  have h1 : ∑ v, Real.log (a v) = 0 := by
    rw [← Real.log_prod (fun v _ => (ha v).ne'), hp, Real.log_one]
  have h2 : ∑ v, (a v - 1 - Real.log (a v)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hs, h1]; simp
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => by
    linarith [Real.log_le_sub_one_of_pos (ha v)]).mp h2 v (mem_univ v)
  by_contra hne
  linarith [Real.log_lt_sub_one_of_pos (ha v) hne]

theorem scale_Phi (e : ℝ) (d z : Fin 6 → ℝ) (K : ℝ) :
    e ^ 6 * Phi d z K = (∏ v, e * d v) - e ^ 2 * S1 (fun v => e * d v) z
      + e ^ 4 * S2 (fun v => e * d v) z - e ^ 6 * K := by
  simp only [Phi, S1, S2, Fin.prod_univ_six]; ring

theorem hasDerivAt_line {b σ : ℝ} {s : ℝ → ℝ} (hs : Tendsto s (𝓝[≠] 0) (𝓝 σ)) :
    HasDerivAt (fun e => -b + e * s e) σ 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine hs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  have he' : e ≠ 0 := he
  simp [slope_def_field, he']

/-- **Leading terms.** If the two determinants agree near `e = 0`, where the diagonal entries are
`-b v / e + s v` and `-3 / e + t v` and all `s v`, `t v` have the same nonzero limit, then `b = 3`. -/
theorem lead {b z z' : Fin 6 → ℝ} {K K' σ : ℝ} (hb : ∀ v, 0 < b v) (hσ : σ ≠ 0)
    {d d' s t : Fin 6 → ℝ → ℝ} (hs : ∀ v, Tendsto (s v) (𝓝[≠] 0) (𝓝 σ))
    (ht : ∀ v, Tendsto (t v) (𝓝[≠] 0) (𝓝 σ))
    (hd : ∀ᶠ e in 𝓝[≠] 0, ∀ v, e * d v e = -b v + e * s v e)
    (hd' : ∀ᶠ e in 𝓝[≠] 0, ∀ v, e * d' v e = -3 + e * t v e)
    (H : ∀ᶠ e in 𝓝[≠] 0, Phi (fun v => d v e) z K = Phi (fun v => d' v e) z' K') (v : Fin 6) :
    b v = 3 := by
  let p : Fin 6 → ℝ → ℝ := fun v e => -b v + e * s v e
  let q : Fin 6 → ℝ → ℝ := fun v e => -3 + e * t v e
  have hp : ∀ v, HasDerivAt (p v) σ 0 := fun v => hasDerivAt_line (hs v)
  have hq : ∀ v, HasDerivAt (q v) σ 0 := fun v => hasDerivAt_line (ht v)
  let Q : ℝ → ℝ := fun e => (S1 (fun v => p v e) z - S1 (fun v => q v e) z')
    - e ^ 2 * (S2 (fun v => p v e) z - S2 (fun v => q v e) z') + e ^ 4 * (K - K')
  have hQ : Tendsto Q (𝓝[≠] 0) (𝓝 (Q 0)) := by
    have hpc : ∀ v, ContinuousAt (p v) 0 := fun v => (hp v).continuousAt
    have hqc : ∀ v, ContinuousAt (q v) 0 := fun v => (hq v).continuousAt
    have : ContinuousAt Q 0 := by
      simp only [Q, S1, S2]
      fun_prop (disch := assumption)
    exact this.tendsto.mono_left nhdsWithin_le_nhds
  have key : ∀ᶠ e in 𝓝[≠] 0, (∏ v, p v e) - ∏ v, q v e = e ^ 2 * Q e := by
    filter_upwards [hd, hd', H] with e h1 h2 h3
    have h4 := scale_Phi e (fun v => d v e) z K
    have h5 := scale_Phi e (fun v => d' v e) z' K'
    simp only [h1] at h4
    simp only [h2] at h5
    rw [h3, h5] at h4
    simp only [Q, p, q]
    linarith
  have hP := HasDerivAt.fun_finset_prod (u := univ) fun v _ => hp v
  have hQ' := HasDerivAt.fun_finset_prod (u := univ) fun v _ => hq v
  have hf := hP.sub hQ'
  -- values at zero
  have h0 : (∏ v, p v 0) - ∏ v, q v 0 = 0 := by
    have h1 : Tendsto (fun e => (∏ v, p v e) - ∏ v, q v e) (𝓝[≠] 0)
        (𝓝 ((∏ v, p v 0) - ∏ v, q v 0)) := hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun e : ℝ => e ^ 2 * Q e) (𝓝[≠] 0) (𝓝 (0 ^ 2 * Q 0)) :=
      (((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).mul hQ
    have h3 := tendsto_nhds_unique (h1.congr' key) h2
    simpa using h3
  -- derivatives at zero
  have h1 : HasDerivAt (fun e => (∏ v, p v e) - ∏ v, q v e) 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have h2 : Tendsto (fun e : ℝ => e * Q e) (𝓝[≠] 0) (𝓝 (0 * Q 0)) :=
      ((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).mul hQ
    rw [zero_mul] at h2
    refine h2.congr' ?_
    filter_upwards [key, self_mem_nhdsWithin] with e h3 h4
    have h5 : e ≠ 0 := h4
    rw [slope_def_field, h3, h0]
    field_simp
    ring
  have h2 := hf.unique h1
  simp only [p, q, zero_mul, add_zero, Fin.prod_univ_six, Fin.sum_univ_six, smul_eq_mul] at h0 h2
  have e0 : (univ : Finset (Fin 6)).erase 0 = {1, 2, 3, 4, 5} := by decide
  have e1 : (univ : Finset (Fin 6)).erase 1 = {0, 2, 3, 4, 5} := by decide
  have e2 : (univ : Finset (Fin 6)).erase 2 = {0, 1, 3, 4, 5} := by decide
  have e3 : (univ : Finset (Fin 6)).erase 3 = {0, 1, 2, 4, 5} := by decide
  have e4 : (univ : Finset (Fin 6)).erase 4 = {0, 1, 2, 3, 5} := by decide
  have e5 : (univ : Finset (Fin 6)).erase 5 = {0, 1, 2, 3, 4} := by decide
  rw [e0, e1, e2, e3, e4, e5] at h2
  simp at h2
  have hb0 := (hb 0).ne'
  have hb1 := (hb 1).ne'
  have hb2 := (hb 2).ne'
  have hb3 := (hb 3).ne'
  have hb4 := (hb 4).ne'
  have hb5 := (hb 5).ne'
  have hprod : b 0 * b 1 * b 2 * b 3 * b 4 * b 5 = 729 := by linarith
  have hsum : b 1 * b 2 * b 3 * b 4 * b 5 + b 0 * b 2 * b 3 * b 4 * b 5 + b 0 * b 1 * b 3 * b 4 * b 5
      + b 0 * b 1 * b 2 * b 4 * b 5 + b 0 * b 1 * b 2 * b 3 * b 5 + b 0 * b 1 * b 2 * b 3 * b 4
      = 1458 := by
    apply mul_left_cancel₀ hσ
    linarith
  have h6 := eq_one_of_prod_sum (a := fun v => 3 / b v) (fun v => div_pos (by norm_num) (hb v))
    (by
      simp only [Fin.prod_univ_six]
      field_simp
      linarith)
    (by
      simp only [Fin.sum_univ_six]
      field_simp
      linarith) v
  have := hb v
  field_simp at h6
  linarith

end LabelAverage
