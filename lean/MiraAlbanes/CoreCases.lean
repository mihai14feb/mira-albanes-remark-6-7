import MiraAlbanes.CoreDet

open Finset

namespace LabelAverage

theorem core_solve {e a b p q r : ℝ} (s4 : e = 1) (s5 : 16 * e + 8 * (a + b) + 4 * (p + q + r) = 44)
    (s2 : e + 2 * (a + b) + 4 * (p + q + r) = 17) (r4 : e * (p + q + r) + a * b = 4) (r3 : p * r = 1)
    (r5 : 4 * (e * (p + q + r) + a * b) + 2 * (a * (q + r) + b * (p + q)) + p * r = 25) :
    e = 1 ∧ a = 1 ∧ b = 1 ∧ p = 1 ∧ q = 1 ∧ r = 1 := by
  subst s4
  have h1 : a + b = 2 := by linarith
  have h2 : p + q + r = 3 := by linarith
  have h3 : a * b = 1 := by linarith
  have h4 : (a - 1) ^ 2 = 0 := by
    have : b = 2 - a := by linarith
    subst this; linarith
  have ha : a = 1 := by linarith [pow_eq_zero_iff (two_ne_zero) |>.mp h4]
  have hb : b = 1 := by linarith
  subst ha hb
  have hq : q = 1 := by linarith
  have h5 : (p - 1) ^ 2 = 0 := by
    have : r = 2 - p := by linarith
    subst this; linarith
  have hp : p = 1 := by linarith [pow_eq_zero_iff (two_ne_zero) |>.mp h5]
  exact ⟨rfl, rfl, rfl, hp, hq, by linarith⟩

/-- The two vertices with `h = 4` are adjacent, and then all squared weights are one. -/
theorem core_cases {h z : Fin 6 → ℝ} (hv : ∀ v, h v = 4 ∨ h v = 3)
    (p5 : (5 - h 0) * (5 - h 1) * (5 - h 2) * (5 - h 3) * (5 - h 4) * (5 - h 5) = 16)
    (s4 : S1 (fun v => 4 - h v) z = 1) (s5 : S1 (fun v => 5 - h v) z = 44)
    (s2 : S1 (fun v => 2 - h v) z = 17) (r4 : S2 (fun v => 4 - h v) z = 4)
    (r3 : S2 (fun v => 3 - h v) z = 1) (r5 : S2 (fun v => 5 - h v) z = 25) :
    z 0 = 1 ∧ z 1 = 1 ∧ z 2 = 1 ∧ z 3 = 1 ∧ z 4 = 1 ∧ z 5 = 1 := by
  simp only [S1, S2] at s4 s5 s2 r4 r3 r5
  rcases hv 0 with e0 | e0 <;> rcases hv 1 with e1 | e1 <;> rcases hv 2 with e2 | e2 <;>
    rcases hv 3 with e3 | e3 <;> rcases hv 4 with e4 | e4 <;> rcases hv 5 with e5 | e5 <;>
    rw [e0, e1, e2, e3, e4, e5] at p5 <;> norm_num at p5 <;>
    rw [e0, e1, e2, e3, e4, e5] at s4 <;> norm_num at s4 <;>
    rw [e0, e1, e2, e3, e4, e5] at s5 s2 r4 r3 r5 <;> norm_num at s5 s2 r4 r3 r5 <;>
    first
    | (have k : z 0 = 1 := s4
       obtain ⟨h0, h1, h2, h3, h4, h5⟩ := core_solve (e := z 0) (a := z 1) (b := z 5) (p := z 2)
            (q := z 3) (r := z 4) k (by linarith only [s5]) (by linarith only [s2])
            (by linarith only [r4]) (by linarith only [r3]) (by linarith only [r5])
       exact ⟨h0, h1, h3, h4, h5, h2⟩)
    | (have k : z 1 = 1 := s4
       obtain ⟨h0, h1, h2, h3, h4, h5⟩ := core_solve (e := z 1) (a := z 2) (b := z 0) (p := z 3)
            (q := z 4) (r := z 5) k (by linarith only [s5]) (by linarith only [s2])
            (by linarith only [r4]) (by linarith only [r3]) (by linarith only [r5])
       exact ⟨h2, h0, h1, h3, h4, h5⟩)
    | (have k : z 2 = 1 := s4
       obtain ⟨h0, h1, h2, h3, h4, h5⟩ := core_solve (e := z 2) (a := z 3) (b := z 1) (p := z 4)
            (q := z 5) (r := z 0) k (by linarith only [s5]) (by linarith only [s2])
            (by linarith only [r4]) (by linarith only [r3]) (by linarith only [r5])
       exact ⟨h5, h2, h0, h1, h3, h4⟩)
    | (have k : z 3 = 1 := s4
       obtain ⟨h0, h1, h2, h3, h4, h5⟩ := core_solve (e := z 3) (a := z 4) (b := z 2) (p := z 5)
            (q := z 0) (r := z 1) k (by linarith only [s5]) (by linarith only [s2])
            (by linarith only [r4]) (by linarith only [r3]) (by linarith only [r5])
       exact ⟨h4, h5, h2, h0, h1, h3⟩)
    | (have k : z 4 = 1 := s4
       obtain ⟨h0, h1, h2, h3, h4, h5⟩ := core_solve (e := z 4) (a := z 5) (b := z 3) (p := z 0)
            (q := z 1) (r := z 2) k (by linarith only [s5]) (by linarith only [s2])
            (by linarith only [r4]) (by linarith only [r3]) (by linarith only [r5])
       exact ⟨h3, h4, h5, h2, h0, h1⟩)
    | (have k : z 5 = 1 := s4
       obtain ⟨h0, h1, h2, h3, h4, h5⟩ := core_solve (e := z 5) (a := z 0) (b := z 4) (p := z 1)
            (q := z 2) (r := z 3) k (by linarith only [s5]) (by linarith only [s2])
            (by linarith only [r4]) (by linarith only [r3]) (by linarith only [r5])
       exact ⟨h1, h3, h4, h5, h2, h0⟩)

end LabelAverage
