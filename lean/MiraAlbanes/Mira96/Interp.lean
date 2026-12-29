import MiraAlbanes.Mira96.Core96
import MiraAlbanes.Mira96.Moments

/-!
# Interpolation on the cycle

With rigid arms and base, the cycle determinants of the weighting and of the labellings agree on the curve
`(A, t) = (Vf x, 1 / Yc x)`. Three points of the curve over each `A > 1` and polynomiality give agreement
for all `(A, t)`, and the algebra of the earlier counterexample finishes the argument.
-/

open Matrix Finset Module Polynomial

namespace LabelAverage.Mira96

theorem Yc_eq {x : ℝ} (hx : x ≠ 0) (hx1 : x ^ 2 - 1 ≠ 0) : 3 * Yc x = 4 * Vf x - x := by
  rw [Yc, Vf, yy_eq hx]
  field_simp
  ring

theorem Vf_eq {x : ℝ} (hx : x ≠ 0) (hx1 : x ^ 2 - 1 ≠ 0) {A : ℝ}
    (h : x ^ 3 - A * x ^ 2 - 4 * x + A = 0) : Vf x = A := by
  rw [Vf, yy_eq hx, div_div_eq_mul_div]
  field_simp
  linear_combination h

/-- Three distinct real roots of `x³ - A x² - 4 x + A` for `A > 1`. -/
theorem three_roots {A : ℝ} (hA : 1 < A) : ∃ x : Fin 3 → ℝ, Function.Injective x ∧
    ∀ j, x j ^ 3 - A * x j ^ 2 - 4 * x j + A = 0 := by
  let g : ℝ → ℝ := fun x => x ^ 3 - A * x ^ 2 - 4 * x + A
  have hg : Continuous g := by fun_prop
  obtain ⟨x1, ⟨a1, b1⟩, e1⟩ := intermediate_value_Ioo (by norm_num : (-2 : ℝ) ≤ -1) hg.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (g (-2)) (g (-1)) from ⟨by simp only [g]; nlinarith, by simp only [g]; nlinarith⟩)
  obtain ⟨x2, ⟨a2, b2⟩, e2⟩ := intermediate_value_Ioo' (by norm_num : (-1 : ℝ) ≤ 1) hg.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (g 1) (g (-1)) from ⟨by simp only [g]; nlinarith, by simp only [g]; nlinarith⟩)
  obtain ⟨x3, ⟨a3, b3⟩, e3⟩ := intermediate_value_Ioo (by linarith : (1 : ℝ) ≤ A + 4) hg.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (g 1) (g (A + 4)) from ⟨by simp only [g]; nlinarith, by simp only [g]; nlinarith⟩)
  refine ⟨![x1, x2, x3], ?_, ?_⟩
  · have hm : StrictMono ![x1, x2, x3] := by
      refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
      fin_cases i <;> simp <;> linarith
    exact hm.injective
  · intro j; fin_cases j
    · exact e1
    · exact e2
    · exact e3

theorem root_facts {A x : ℝ} (hA : 1 < A) (h : x ^ 3 - A * x ^ 2 - 4 * x + A = 0) :
    x ≠ 0 ∧ x ^ 2 - 1 ≠ 0 ∧ x ≠ 4 * A := by
  refine ⟨fun e => by rw [e] at h; linarith, fun e => ?_, fun e => ?_⟩
  · have : x ^ 2 = 1 := by linarith
    have h3 : x ^ 3 = x := by rw [pow_succ, this, one_mul]
    rw [h3, this] at h
    have : x = 0 := by linarith
    rw [this] at e; norm_num at e
  · rw [e] at h; nlinarith

/-- A quadratic with three distinct roots vanishes. -/
theorem quad_zero {a b c t1 t2 t3 : ℝ} (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3)
    (e1 : a + b * t1 + c * t1 ^ 2 = 0) (e2 : a + b * t2 + c * t2 ^ 2 = 0)
    (e3 : a + b * t3 + c * t3 ^ 2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have k1 : (t1 - t2) * (b + c * (t1 + t2)) = 0 := by linear_combination e1 - e2
  have k2 : (t1 - t3) * (b + c * (t1 + t3)) = 0 := by linear_combination e1 - e3
  have l1 := (mul_eq_zero.mp k1).resolve_left (sub_ne_zero.mpr h12)
  have l2 := (mul_eq_zero.mp k2).resolve_left (sub_ne_zero.mpr h13)
  have k3 : c * (t2 - t3) = 0 := by linear_combination l1 - l2
  have hc := (mul_eq_zero.mp k3).resolve_right (sub_ne_zero.mpr h23)
  have hb : b = 0 := by rw [hc] at l1; linarith
  refine ⟨?_, hb, hc⟩
  rw [hb, hc] at e1; linarith

/-- The difference of the two cycle determinants is quadratic in `t`. -/
theorem quad_form (h z : Fin 6 → ℝ) (K K' A : ℝ) (h2 : h 2 = 0) (h3 : h 3 = 0) (h4 : h 4 = 0)
    (h5 : h 5 = 0) (t : ℝ) :
    Phi (fun v => A - t * h v) z K - Phi (fun v => A - t * (marks v : ℝ)) (fun _ => 1) K' =
      (Phi (fun v => A - 0 * h v) z K - Phi (fun v => A - 0 * (marks v : ℝ)) (fun _ => 1) K') +
      ((Phi (fun v => A - 1 * h v) z K - Phi (fun v => A - 1 * (marks v : ℝ)) (fun _ => 1) K') -
        (Phi (fun v => A - (-1) * h v) z K -
          Phi (fun v => A - (-1) * (marks v : ℝ)) (fun _ => 1) K')) / 2 * t +
      ((Phi (fun v => A - 1 * h v) z K - Phi (fun v => A - 1 * (marks v : ℝ)) (fun _ => 1) K') +
        (Phi (fun v => A - (-1) * h v) z K -
          Phi (fun v => A - (-1) * (marks v : ℝ)) (fun _ => 1) K') -
        2 * (Phi (fun v => A - 0 * h v) z K -
          Phi (fun v => A - 0 * (marks v : ℝ)) (fun _ => 1) K')) / 2 * t ^ 2 := by
  simp only [Phi, S1, S2, h2, h3, h4, h5, marks]
  norm_num
  ring

variable {W : Matrix Vtx Vtx ℝ}

theorem h_free (v : Fin 6) (hv : 2 ≤ v.val) : bsum (old (old W)) v = 0 := by
  have : marks v = 0 := by fin_cases v <;> simp_all [marks]
  unfold bsum
  have : IsEmpty (Fin (marks v)) := by rw [this]; infer_instance
  simp

variable [DecidableRel G96.Adj]

/-- **The identity on the whole plane.** -/
theorem plane (h : Weighting G96 W) (hav : ∀ x : ℂ, (nmat (fun _ => x) W).det = avgDet G96 x)
    (h1 : Rig W) (h2 : BRig W) (A t : ℝ) :
    Phi (fun v => A - t * bsum (old (old W)) v) (sqw (onCycle W)) (cst (onCycle W)) =
      Phi (fun v => A - t * (marks v : ℝ)) (fun _ => 1) Kav := by
  -- on the curve
  have curve : ∀ x : ℝ, x ≠ 0 → yy x ≠ 0 → Yc x ≠ 0 →
      Phi (fun v => Vf x - (1 / Yc x) * bsum (old (old W)) v) (sqw (onCycle W)) (cst (onCycle W)) =
        Phi (fun v => Vf x - (1 / Yc x) * (marks v : ℝ)) (fun _ => 1) Kav := by
    intro x hx hy hc
    have e := hav (x : ℂ)
    rw [det_core96 h h1 h2 hx hy hc, avg_core hx hy hc] at e
    have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
    have hy' : (yy x : ℂ) ≠ 0 := by exact_mod_cast hy
    have hc' : (Yc x : ℂ) ≠ 0 := by exact_mod_cast hc
    have e2 := mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hx') (pow_ne_zero _ hy'))
      (pow_ne_zero _ hc')) e
    have e3 : Phi (fun v => Vf x - bsum (old (old W)) v / Yc x) (sqw (onCycle W))
        (cst (onCycle W)) = Phi (fun v => Vf x - (marks v : ℝ) / Yc x) (fun _ => 1) 0 - Kav := by
      exact_mod_cast e2
    rw [Phi_sub _ _ Kav]
    simp only [one_div_mul_eq_div]
    linarith
  -- fixed `A > 1`, all `t`
  have fixA : ∀ A : ℝ, 1 < A → ∀ t : ℝ,
      Phi (fun v => A - t * bsum (old (old W)) v) (sqw (onCycle W)) (cst (onCycle W)) =
        Phi (fun v => A - t * (marks v : ℝ)) (fun _ => 1) Kav := by
    intro A hA
    obtain ⟨x, hxi, hxr⟩ := three_roots hA
    have hval : ∀ j, Phi (fun v => A - (3 / (4 * A - x j)) * bsum (old (old W)) v)
        (sqw (onCycle W)) (cst (onCycle W)) -
        Phi (fun v => A - (3 / (4 * A - x j)) * (marks v : ℝ)) (fun _ => 1) Kav = 0 := by
      intro j
      obtain ⟨hx0, hx1, hx4⟩ := root_facts hA (hxr j)
      have hy : yy (x j) ≠ 0 := by rw [yy_eq hx0]; exact div_ne_zero hx1 hx0
      have hV := Vf_eq hx0 hx1 (hxr j)
      have hY := Yc_eq hx0 hx1
      have hc : Yc (x j) ≠ 0 := by
        intro e; rw [e, hV] at hY; exact hx4 (by linarith)
      have ht : 1 / Yc (x j) = 3 / (4 * A - x j) := by
        rw [← hV, ← hY]; field_simp
      have := curve (x j) hx0 hy hc
      rw [hV, ht] at this
      rw [this, sub_self]
    have hq := fun t => quad_form (bsum (old (old W))) (sqw (onCycle W)) (cst (onCycle W)) Kav A
      (h_free 2 (by decide)) (h_free 3 (by decide)) (h_free 4 (by decide)) (h_free 5 (by decide)) t
    have hinj : Function.Injective fun j => 3 / (4 * A - x j) := by
      intro i j e
      have hi := (root_facts hA (hxr i)).2.2
      have hj := (root_facts hA (hxr j)).2.2
      have hi' : 4 * A - x i ≠ 0 := sub_ne_zero.mpr (Ne.symm hi)
      have hj' : 4 * A - x j ≠ 0 := sub_ne_zero.mpr (Ne.symm hj)
      simp only at e
      field_simp at e
      exact hxi (by linarith)
    obtain ⟨ea, eb, ec⟩ := quad_zero (hinj.ne (by decide : (0 : Fin 3) ≠ 1))
      (hinj.ne (by decide : (0 : Fin 3) ≠ 2)) (hinj.ne (by decide : (1 : Fin 3) ≠ 2))
      ((hq _).symm.trans (hval 0)) ((hq _).symm.trans (hval 1)) ((hq _).symm.trans (hval 2))
    intro t
    have := hq t
    have hD := this
    have hz : Phi (fun v => A - t * bsum (old (old W)) v) (sqw (onCycle W)) (cst (onCycle W)) -
        Phi (fun v => A - t * (marks v : ℝ)) (fun _ => 1) Kav = 0 := by
      linear_combination hD + ea + t * eb + t ^ 2 * ec
    linarith
  -- all `A`
  have hpol : polPhi (fun v => t * bsum (old (old W)) v) (sqw (onCycle W)) (cst (onCycle W)) -
      polPhi (fun v => t * (marks v : ℝ)) (fun _ => 1) Kav = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.Ioi_infinite (1 : ℝ)).mono fun A hA => ?_
    simp only [Set.mem_setOf_eq, IsRoot, eval_sub, eval_polPhi]
    rw [fixA A hA t, sub_self]
  have := congrArg (Polynomial.eval A) hpol
  rw [eval_sub, eval_polPhi, eval_polPhi, eval_zero, sub_eq_zero] at this
  exact this

end LabelAverage.Mira96
