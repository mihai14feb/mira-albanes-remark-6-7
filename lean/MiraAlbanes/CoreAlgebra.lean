import MiraAlbanes.CoreCases

open Finset

namespace LabelAverage

/-- Numbers of pendant vertices attached to the 6-cycle in the first step. -/
def MM : Fin 6 → ℕ := ![4, 4, 3, 3, 3, 3]

theorem Phi_smul (c : ℝ) (d z : Fin 6 → ℝ) (K : ℝ) :
    Phi (fun v => c * d v) z K = c ^ 6 * (d 0 * d 1 * d 2 * d 3 * d 4 * d 5) - c ^ 4 * S1 d z
      + c ^ 2 * S2 d z - K := by
  simp only [Phi, S1, S2]; ring

/-- **Final algebra on the 6-cycle.** -/
theorem core_algebra {h z : Fin 6 → ℝ} {K K' : ℝ}
    (H : ∀ A t : ℝ, t ≠ 0 → Phi (fun v => A - t * h v) z K =
      Phi (fun v => A - t * (MM v : ℝ)) (fun _ => 1) K') : (∀ v, z v = 1) ∧ K = K' := by
  have key : ∀ A c : ℝ, c ≠ 0 → Phi (fun v => c * (A - h v)) z K =
      Phi (fun v => c * (A - (MM v : ℝ))) (fun _ => 1) K' := by
    intro A c hc
    have := H (c * A) c hc
    simpa only [mul_sub] using this
  simp only [Phi_smul] at key
  have hP : ∀ A : ℝ, (A - h 0) * (A - h 1) * (A - h 2) * (A - h 3) * (A - h 4) * (A - h 5) =
      (A - 4) ^ 2 * (A - 3) ^ 4 := by
    intro A
    have h1 := key A 1 (by norm_num)
    have h2 := key A 2 (by norm_num)
    have h3 := key A 3 (by norm_num)
    have h4 := key A 4 (by norm_num)
    simp only [MM, Matrix.cons_val] at h1 h2 h3 h4
    push_cast at h1 h2 h3 h4
    linarith
  have hS : ∀ A : ℝ, S1 (fun v => A - h v) z = S1 (fun v => A - (MM v : ℝ)) fun _ => 1 := by
    intro A
    linarith [key A 1 (by norm_num), key A 2 (by norm_num), key A 3 (by norm_num),
      key A 4 (by norm_num)]
  have hR : ∀ A : ℝ, S2 (fun v => A - h v) z = S2 (fun v => A - (MM v : ℝ)) fun _ => 1 := by
    intro A
    linarith [key A 1 (by norm_num), key A 2 (by norm_num), key A 3 (by norm_num),
      key A 4 (by norm_num)]
  have hK : K = K' := by
    linarith [key 0 1 (by norm_num), key 0 2 (by norm_num), key 0 3 (by norm_num),
      key 0 4 (by norm_num)]
  refine ⟨?_, hK⟩
  have hv : ∀ v, h v = 4 ∨ h v = 3 := by
    intro v
    have h1 := hP (h v)
    have h2 : (h v - h 0) * (h v - h 1) * (h v - h 2) * (h v - h 3) * (h v - h 4) * (h v - h 5)
        = 0 := by fin_cases v <;> simp
    rw [h2] at h1
    rcases mul_eq_zero.mp h1.symm with h3 | h3
    · left; linarith [pow_eq_zero_iff (two_ne_zero) |>.mp h3]
    · right; linarith [pow_eq_zero_iff (four_ne_zero) |>.mp h3]
  have fin : (z 0 = 1 ∧ z 1 = 1 ∧ z 2 = 1 ∧ z 3 = 1 ∧ z 4 = 1 ∧ z 5 = 1) → ∀ v, z v = 1 := by
    rintro ⟨h0, h1, h2, h3, h4, h5⟩ v
    fin_cases v <;> assumption
  refine fin (core_cases hv ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [hP 5]; norm_num
  · rw [hS 4]; norm_num [S1, MM]
  · rw [hS 5]; norm_num [S1, MM]
  · rw [hS 2]; norm_num [S1, MM]
  · rw [hR 4]; norm_num [S2, MM]
  · rw [hR 3]; norm_num [S2, MM]
  · rw [hR 5]; norm_num [S2, MM]

/-- With unit weights the constant term is `0` or `4`. -/
theorem cst_unit {X : Matrix (Fin 6) (Fin 6) ℝ} (h : ∀ v, sqw X v = 1) : cst X = 0 ∨ cst X = 4 := by
  have h0 : X 0 1 ^ 2 = 1 := h 0
  have h1 : X 1 2 ^ 2 = 1 := h 1
  have h2 : X 2 3 ^ 2 = 1 := h 2
  have h3 : X 3 4 ^ 2 = 1 := h 3
  have h4 : X 4 5 ^ 2 = 1 := h 4
  have h5 : X 5 0 ^ 2 = 1 := h 5
  have key : ∀ r : ℝ, r ^ 2 = 1 → r = 1 ∨ r = -1 := fun r hr => by
    have : (r - 1) * (r + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  rw [cst]
  rcases key _ h0 with e0 | e0 <;> rcases key _ h1 with e1 | e1 <;> rcases key _ h2 with e2 | e2 <;>
    rcases key _ h3 with e3 | e3 <;> rcases key _ h4 with e4 | e4 <;> rcases key _ h5 with e5 | e5 <;>
    rw [e0, e1, e2, e3, e4, e5] <;> norm_num

end LabelAverage
