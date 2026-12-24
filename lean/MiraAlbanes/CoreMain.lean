import MiraAlbanes.CoreLimit
import MiraAlbanes.CoreAlgebra

open Finset Filter Topology Polynomial

namespace LabelAverage

/-- The positive solution `x` of `g x = y`. -/
noncomputable def rt (y : ℝ) : ℝ := (y + √(y ^ 2 + 12)) / 2

theorem rt_pos (y : ℝ) : 0 < rt y := by
  have h3 : |y| < √(y ^ 2 + 12) := (Real.lt_sqrt (abs_nonneg y)).mpr (by rw [sq_abs]; linarith)
  have h4 : 0 < y + √(y ^ 2 + 12) := by linarith [neg_abs_le y]
  rw [rt]; positivity

theorem g_rt (y : ℝ) : g (rt y) = y := by
  have h2 := Real.sq_sqrt (show 0 ≤ y ^ 2 + 12 by positivity)
  have h5 : rt y ^ 2 - 3 = y * rt y := by rw [rt]; nlinarith
  have h6 := (rt_pos y).ne'
  rw [g]; field_simp; linarith

theorem continuous_rt : Continuous rt := by unfold rt; fun_prop

theorem g_eq {e : ℝ} (he : e ≠ 0) : g e = (e ^ 2 - 3) / e := by rw [g]; field_simp

theorem g_g_eq {e : ℝ} (he : e ≠ 0) (h1 : e ^ 2 - 3 ≠ 0) :
    g (g e) = ((e ^ 2 - 3) ^ 2 - 3 * e ^ 2) / (e * (e ^ 2 - 3)) := by
  rw [g_eq he, g]; field_simp

/-- Both solutions of `g x = y`. -/
noncomputable def rtb (b : Bool) (y : ℝ) : ℝ := if b then rt y else -3 / rt y

theorem g_rtb (b : Bool) (y : ℝ) : g (rtb b y) = y := by
  cases b
  · simp only [rtb, Bool.false_eq_true, ite_false]
    rw [g_neg_div (rt_pos y).ne', g_rt]
  · simp only [rtb, ite_true]; exact g_rt y

theorem rtb_false_neg (y : ℝ) : rtb false y < 0 := by
  simp only [rtb, Bool.false_eq_true, ite_false]
  exact div_neg_of_neg_of_pos (by norm_num) (rt_pos y)

theorem rtb_true_pos (y : ℝ) : 0 < rtb true y := by
  simp only [rtb, ite_true]; exact rt_pos y

theorem rtb_ne (b : Bool) (y : ℝ) : rtb b y ≠ 0 := by
  cases b
  · exact (rtb_false_neg y).ne
  · exact (rtb_true_pos y).ne'

theorem rtb_inj {b b' : Bool} {y y' : ℝ} (h : rtb b y = rtb b' y') : b = b' ∧ y = y' := by
  refine ⟨?_, by rw [← g_rtb b y, h, g_rtb]⟩
  cases b <;> cases b'
  · rfl
  · linarith [rtb_false_neg y, rtb_true_pos y']
  · linarith [rtb_true_pos y, rtb_false_neg y']
  · rfl

/-- `Phi` with diagonal `X - c v`, as a polynomial. -/
noncomputable def polPhi (c z : Fin 6 → ℝ) (K : ℝ) : ℝ[X] :=
  (X - C (c 0)) * (X - C (c 1)) * (X - C (c 2)) * (X - C (c 3)) * (X - C (c 4)) * (X - C (c 5))
  - (C (z 0) * ((X - C (c 2)) * (X - C (c 3)) * (X - C (c 4)) * (X - C (c 5))) +
    C (z 1) * ((X - C (c 0)) * (X - C (c 3)) * (X - C (c 4)) * (X - C (c 5))) +
    C (z 2) * ((X - C (c 0)) * (X - C (c 1)) * (X - C (c 4)) * (X - C (c 5))) +
    C (z 3) * ((X - C (c 0)) * (X - C (c 1)) * (X - C (c 2)) * (X - C (c 5))) +
    C (z 4) * ((X - C (c 0)) * (X - C (c 1)) * (X - C (c 2)) * (X - C (c 3))) +
    C (z 5) * ((X - C (c 1)) * (X - C (c 2)) * (X - C (c 3)) * (X - C (c 4))))
  + (C (z 0 * z 2) * ((X - C (c 4)) * (X - C (c 5))) + C (z 0 * z 3) * ((X - C (c 2)) * (X - C (c 5))) +
    C (z 0 * z 4) * ((X - C (c 2)) * (X - C (c 3))) + C (z 1 * z 3) * ((X - C (c 0)) * (X - C (c 5))) +
    C (z 1 * z 4) * ((X - C (c 0)) * (X - C (c 3))) + C (z 1 * z 5) * ((X - C (c 3)) * (X - C (c 4))) +
    C (z 2 * z 4) * ((X - C (c 0)) * (X - C (c 1))) + C (z 2 * z 5) * ((X - C (c 1)) * (X - C (c 4))) +
    C (z 3 * z 5) * ((X - C (c 1)) * (X - C (c 2))))
  - C K

theorem eval_polPhi (c z : Fin 6 → ℝ) (K A : ℝ) :
    (polPhi c z K).eval A = Phi (fun v => A - c v) z K := by
  simp only [polPhi, Phi, S1, S2, eval_add, eval_sub, eval_mul, eval_X, eval_C]

theorem natDegree_polPhi (c z : Fin 6 → ℝ) (K : ℝ) : (polPhi c z K).natDegree ≤ 6 := by
  unfold polPhi
  compute_degree

theorem eventually_ne0 {f : ℝ → ℝ} (hf : ContinuousAt f 0) (h : f 0 ≠ 0) :
    ∀ᶠ e in 𝓝[≠] (0 : ℝ), f e ≠ 0 :=
  (hf.eventually_ne h).filter_mono nhdsWithin_le_nhds

theorem tendsto0 {f : ℝ → ℝ} {σ : ℝ} (hf : ContinuousAt f 0) (h : f 0 = σ) :
    Tendsto f (𝓝[≠] (0 : ℝ)) (𝓝 σ) := by
  rw [← h]; exact hf.tendsto.mono_left nhdsWithin_le_nhds

/-- **The core.** -/
theorem core {b1 b2 h z : Fin 6 → ℝ} {K K' : ℝ} (hb1 : ∀ v, 0 < b1 v) (hb2 : ∀ v, 0 < b2 v)
    (H : ∀ x, x ≠ 0 → g x ≠ 0 → g (g x) ≠ 0 → g (g (g x)) ≠ 0 →
      Phi (fun v => x - b1 v / g x - b2 v / g (g x) - h v / g (g (g x))) z K =
      Phi (fun v => x - 3 / g x - 3 / g (g x) - (MM v : ℝ) / g (g (g x))) (fun _ => 1) K') :
    (∀ v, z v = 1) ∧ K = K' := by
  have n1 : ∀ᶠ e in 𝓝[≠] (0 : ℝ), e ^ 2 - 3 ≠ 0 :=
    eventually_ne0 (f := fun e => e ^ 2 - 3) (by fun_prop) (by norm_num)
  have n2 : ∀ᶠ e in 𝓝[≠] (0 : ℝ), (e ^ 2 - 3) ^ 2 - 3 * e ^ 2 ≠ 0 :=
    eventually_ne0 (f := fun e => (e ^ 2 - 3) ^ 2 - 3 * e ^ 2) (by fun_prop) (by norm_num)
  have n0 : ∀ᶠ e in 𝓝[≠] (0 : ℝ), e ≠ 0 := self_mem_nhdsWithin
  have hrt : ContinuousAt rt 0 := continuous_rt.continuousAt
  have hrt2 : ContinuousAt (fun e => rt (rt e)) 0 := (continuous_rt.comp continuous_rt).continuousAt
  -- first layer
  have l1 : ∀ v, b1 v = 3 := by
    have hc : ∀ p q : ℝ, Tendsto (fun e : ℝ => rt e - p * (e / (e ^ 2 - 3))
        - q * (e * (e ^ 2 - 3) / ((e ^ 2 - 3) ^ 2 - 3 * e ^ 2))) (𝓝[≠] 0) (𝓝 (rt 0)) := by
      intro p q
      refine tendsto0 ?_ (by simp)
      fun_prop (disch := norm_num)
    refine lead (σ := rt 0) (z := z) (K := K) (z' := fun _ => 1) (K' := K') hb1 (rt_pos 0).ne'
      (d := fun v e => rt e - b1 v / e - b2 v / g e - h v / g (g e))
      (d' := fun v e => rt e - 3 / e - 3 / g e - (MM v : ℝ) / g (g e))
      (fun v => hc (b2 v) (h v)) (fun v => hc 3 (MM v)) ?_ ?_ ?_
    · filter_upwards [n0, n1, n2] with e h0 h1 h2 v
      rw [g_g_eq h0 h1, g_eq h0]; field_simp; ring
    · filter_upwards [n0, n1, n2] with e h0 h1 h2 v
      rw [g_g_eq h0 h1, g_eq h0]; field_simp; ring
    · filter_upwards [n0, n1, n2] with e h0 h1 h2
      have := H (rt e) (rt_pos e).ne'
      rw [g_rt] at this
      exact this h0 (by rw [g_eq h0]; exact div_ne_zero h1 h0)
        (by rw [g_g_eq h0 h1]; exact div_ne_zero h2 (mul_ne_zero h0 h1))
  simp only [l1] at H
  -- second layer
  have l2 : ∀ v, b2 v = 3 := by
    have hσ : rt (rt 0) - 3 / rt 0 ≠ 0 := by
      have h1 := g_rt 0
      have h2 := g_rt (rt 0)
      have h3 : 0 < 3 / rt (rt 0) := div_pos (by norm_num) (rt_pos _)
      rw [g] at h1 h2
      linarith
    have hc : ∀ q : ℝ, Tendsto (fun e : ℝ => rt (rt e) - 3 / rt e - q * (e / (e ^ 2 - 3)))
        (𝓝[≠] 0) (𝓝 (rt (rt 0) - 3 / rt 0)) := by
      intro q
      refine tendsto0 ?_ (by simp)
      have h1 : ContinuousAt (fun e => 3 / rt e) 0 := continuousAt_const.div hrt (rt_pos 0).ne'
      have h2 : ContinuousAt (fun e : ℝ => q * (e / (e ^ 2 - 3))) 0 := by
        fun_prop (disch := norm_num)
      exact (hrt2.sub h1).sub h2
    refine lead (σ := rt (rt 0) - 3 / rt 0) (z := z) (K := K) (z' := fun _ => 1) (K' := K')
      hb2 hσ
      (d := fun v e => rt (rt e) - 3 / rt e - b2 v / e - h v / g e)
      (d' := fun v e => rt (rt e) - 3 / rt e - 3 / e - (MM v : ℝ) / g e)
      (fun v => hc (h v)) (fun v => hc (MM v)) ?_ ?_ ?_
    · filter_upwards [n0, n1] with e h0 h1 v
      have := (rt_pos e).ne'
      rw [g_eq h0]; field_simp; ring
    · filter_upwards [n0, n1] with e h0 h1 v
      have := (rt_pos e).ne'
      rw [g_eq h0]; field_simp; ring
    · filter_upwards [n0, n1] with e h0 h1
      have := H (rt (rt e)) (rt_pos _).ne'
      rw [g_rt, g_rt] at this
      exact this (rt_pos _).ne' h0 (by rw [g_eq h0]; exact div_ne_zero h1 h0)
  simp only [l2] at H
  -- eight values of `x` for each value of `g (g (g x))`
  refine core_algebra (h := h) fun A t ht => ?_
  set Y : ℝ := 1 / t with hY
  have hY0 : Y ≠ 0 := by rw [hY]; exact one_div_ne_zero ht
  let F : Bool × Bool × Bool → ℝ := fun b => rtb b.1 (rtb b.2.1 (rtb b.2.2 Y))
  have hF : Function.Injective fun b => Y + 3 / F b := by
    intro b b' hbb
    have h1 : 3 / F b = 3 / F b' := by simpa using hbb
    have h2 : F b = F b' := by
      have hb := rtb_ne b.1 (rtb b.2.1 (rtb b.2.2 Y))
      have hb' := rtb_ne b'.1 (rtb b'.2.1 (rtb b'.2.2 Y))
      change F b ≠ 0 at hb
      change F b' ≠ 0 at hb'
      field_simp at h1
      linarith
    obtain ⟨h3, h4⟩ := rtb_inj h2
    obtain ⟨h5, h6⟩ := rtb_inj h4
    obtain ⟨h7, -⟩ := rtb_inj h6
    exact Prod.ext h3 (Prod.ext h5 h7)
  have hz : polPhi (fun v => t * h v) z K - polPhi (fun v => t * (MM v : ℝ)) (fun _ => 1) K' = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (univ.image fun b => Y + 3 / F b) ?_ ?_
    · intro r hr
      obtain ⟨b, -, rfl⟩ := mem_image.mp hr
      have e1 : g (F b) = rtb b.2.1 (rtb b.2.2 Y) := g_rtb _ _
      have e2 : g (g (F b)) = rtb b.2.2 Y := by rw [e1, g_rtb]
      have e3 : g (g (g (F b))) = Y := by rw [e2, g_rtb]
      have h1 := H (F b) (rtb_ne _ _) (by rw [e1]; exact rtb_ne _ _) (by rw [e2]; exact rtb_ne _ _)
        (by rw [e3]; exact hY0)
      have h2 : F b - 3 / g (F b) - 3 / g (g (F b)) = Y + 3 / F b := by
        have k1 : g (F b) = F b - 3 / F b := rfl
        have k2 : g (g (F b)) = g (F b) - 3 / g (F b) := rfl
        have k3 : g (g (g (F b))) = g (g (F b)) - 3 / g (g (F b)) := rfl
        linarith
      rw [h2, e3] at h1
      have h3 : ∀ r : ℝ, r / Y = t * r := fun r => by rw [hY]; field_simp
      simp only [h3] at h1
      rw [eval_sub, eval_polPhi, eval_polPhi, h1, sub_self]
    · rw [card_image_of_injective _ hF]
      have h1 : (univ : Finset (Bool × Bool × Bool)).card = 8 := by decide
      rw [h1]
      refine lt_of_le_of_lt (natDegree_sub_le _ _) ?_
      have := natDegree_polPhi (fun v => t * h v) z K
      have := natDegree_polPhi (fun v => t * (MM v : ℝ)) (fun _ => 1) K'
      omega
  have := congrArg (Polynomial.eval A) hz
  rw [eval_sub, eval_polPhi, eval_polPhi, eval_zero] at this
  linarith

end LabelAverage
