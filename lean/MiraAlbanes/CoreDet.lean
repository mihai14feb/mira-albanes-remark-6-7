import MiraAlbanes.Layers
import Mathlib.Combinatorics.SimpleGraph.Circulant

open Matrix Finset

namespace LabelAverage

/-- The part of the determinant on the 6-cycle with one cycle edge. -/
def S1 (d z : Fin 6 → ℝ) : ℝ :=
  z 0 * (d 2 * d 3 * d 4 * d 5) + z 1 * (d 0 * d 3 * d 4 * d 5) + z 2 * (d 0 * d 1 * d 4 * d 5) +
  z 3 * (d 0 * d 1 * d 2 * d 5) + z 4 * (d 0 * d 1 * d 2 * d 3) + z 5 * (d 1 * d 2 * d 3 * d 4)

/-- The part with two disjoint cycle edges. -/
def S2 (d z : Fin 6 → ℝ) : ℝ :=
  z 0 * z 2 * (d 4 * d 5) + z 0 * z 3 * (d 2 * d 5) + z 0 * z 4 * (d 2 * d 3) +
  z 1 * z 3 * (d 0 * d 5) + z 1 * z 4 * (d 0 * d 3) + z 1 * z 5 * (d 3 * d 4) +
  z 2 * z 4 * (d 0 * d 1) + z 2 * z 5 * (d 1 * d 4) + z 3 * z 5 * (d 1 * d 2)

/-- The determinant on the 6-cycle with diagonal `d`, squared weights `z` and constant term `-K`. -/
def Phi (d z : Fin 6 → ℝ) (K : ℝ) : ℝ :=
  d 0 * d 1 * d 2 * d 3 * d 4 * d 5 - S1 d z + S2 d z - K

theorem det_cyclic {R : Type*} [CommRing R] (d a b : Fin 6 → R) :
    (!![d 0, a 0, 0, 0, 0, b 5; b 0, d 1, a 1, 0, 0, 0; 0, b 1, d 2, a 2, 0, 0;
        0, 0, b 2, d 3, a 3, 0; 0, 0, 0, b 3, d 4, a 4; a 5, 0, 0, 0, b 4, d 5] :
      Matrix (Fin 6) (Fin 6) R).det =
    d 0 * d 1 * d 2 * d 3 * d 4 * d 5
    - ((a 0 * b 0) * (d 2 * d 3 * d 4 * d 5) + (a 1 * b 1) * (d 0 * d 3 * d 4 * d 5)
      + (a 2 * b 2) * (d 0 * d 1 * d 4 * d 5) + (a 3 * b 3) * (d 0 * d 1 * d 2 * d 5)
      + (a 4 * b 4) * (d 0 * d 1 * d 2 * d 3) + (a 5 * b 5) * (d 1 * d 2 * d 3 * d 4))
    + ((a 0 * b 0) * (a 2 * b 2) * (d 4 * d 5) + (a 0 * b 0) * (a 3 * b 3) * (d 2 * d 5)
      + (a 0 * b 0) * (a 4 * b 4) * (d 2 * d 3) + (a 1 * b 1) * (a 3 * b 3) * (d 0 * d 5)
      + (a 1 * b 1) * (a 4 * b 4) * (d 0 * d 3) + (a 1 * b 1) * (a 5 * b 5) * (d 3 * d 4)
      + (a 2 * b 2) * (a 4 * b 4) * (d 0 * d 1) + (a 2 * b 2) * (a 5 * b 5) * (d 1 * d 4)
      + (a 3 * b 3) * (a 5 * b 5) * (d 1 * d 2))
    - (a 0 * b 0) * (a 2 * b 2) * (a 4 * b 4) - (a 1 * b 1) * (a 3 * b 3) * (a 5 * b 5)
    - a 0 * a 1 * a 2 * a 3 * a 4 * a 5 - b 0 * b 1 * b 2 * b 3 * b 4 * b 5 := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- The square of the constant term. -/
def cst (X : Matrix (Fin 6) (Fin 6) ℝ) : ℝ := (X 0 1 * X 2 3 * X 4 5 - X 1 2 * X 3 4 * X 5 0) ^ 2

/-- The squared weights along the cycle. -/
def sqw (X : Matrix (Fin 6) (Fin 6) ℝ) : Fin 6 → ℝ :=
  ![X 0 1 ^ 2, X 1 2 ^ 2, X 2 3 ^ 2, X 3 4 ^ 2, X 4 5 ^ 2, X 5 0 ^ 2]

theorem det_core {X : Matrix (Fin 6) (Fin 6) ℝ} (h : Weighting (SimpleGraph.cycleGraph 6) X)
    (d : Fin 6 → ℝ) : (nmat (fun v => (d v : ℂ)) X).det = (Phi d (sqw X) (cst X) : ℂ) := by
  have h0 : ∀ u v, ¬ (SimpleGraph.cycleGraph 6).Adj u v → X u v = 0 := fun u v huv => by
    by_contra h1
    exact huv ((h.supp u v).mp h1)
  let a : Fin 6 → ℂ := ![Complex.I * X 0 1, Complex.I * X 1 2, Complex.I * X 2 3, Complex.I * X 3 4,
    Complex.I * X 4 5, Complex.I * X 5 0]
  let b : Fin 6 → ℂ := ![-(Complex.I * X 0 1), -(Complex.I * X 1 2), -(Complex.I * X 2 3),
    -(Complex.I * X 3 4), -(Complex.I * X 4 5), -(Complex.I * X 5 0)]
  have k0 := h.skew 1 0
  have k1 := h.skew 2 1
  have k2 := h.skew 3 2
  have k3 := h.skew 4 3
  have k4 := h.skew 5 4
  have k5 := h.skew 0 5
  have e : nmat (fun v => (d v : ℂ)) X =
      !![(d 0 : ℂ), a 0, 0, 0, 0, b 5; b 0, (d 1 : ℂ), a 1, 0, 0, 0; 0, b 1, (d 2 : ℂ), a 2, 0, 0;
        0, 0, b 2, (d 3 : ℂ), a 3, 0; 0, 0, 0, b 3, (d 4 : ℂ), a 4; a 5, 0, 0, 0, b 4, (d 5 : ℂ)] := by
    ext u v
    by_cases huv : (SimpleGraph.cycleGraph 6).Adj u v
    · have hne := huv.ne
      revert hne
      fin_cases u <;> fin_cases v <;> first
        | (exfalso; revert huv; decide)
        | (intro _; simp [nmat, a]; done)
        | (intro _; simp [nmat, b, k0, k1, k2, k3, k4, k5]; done)
    · by_cases hne : u = v
      · subst hne
        have := h0 u u huv
        fin_cases u <;> simp_all [nmat]
      · have := h0 u v huv
        fin_cases u <;> fin_cases v <;> first
          | (exfalso; exact hne rfl)
          | (exfalso; exact huv (by decide))
          | simp_all [nmat]
  have hI := Complex.I_sq
  have hab : ∀ r : ℝ, (Complex.I * (r : ℂ)) * -(Complex.I * r) = (r : ℂ) ^ 2 := fun r => by
    linear_combination (-(r : ℂ) ^ 2) * hI
  rw [e, det_cyclic (fun v => (d v : ℂ)) a b]
  have p0 : a 0 * b 0 = (X 0 1 : ℂ) ^ 2 := hab _
  have p1 : a 1 * b 1 = (X 1 2 : ℂ) ^ 2 := hab _
  have p2 : a 2 * b 2 = (X 2 3 : ℂ) ^ 2 := hab _
  have p3 : a 3 * b 3 = (X 3 4 : ℂ) ^ 2 := hab _
  have p4 : a 4 * b 4 = (X 4 5 : ℂ) ^ 2 := hab _
  have p5 : a 5 * b 5 = (X 5 0 : ℂ) ^ 2 := hab _
  have hI6 : Complex.I ^ 6 = -1 := by
    rw [show 6 = 2 * 3 by norm_num, pow_mul, hI]; norm_num
  have pa : a 0 * a 1 * a 2 * a 3 * a 4 * a 5 =
      -((X 0 1 : ℂ) * X 1 2 * X 2 3 * X 3 4 * X 4 5 * X 5 0) := by
    change (Complex.I * (X 0 1 : ℂ)) * (Complex.I * X 1 2) * (Complex.I * X 2 3) * (Complex.I * X 3 4)
      * (Complex.I * X 4 5) * (Complex.I * X 5 0) = _
    linear_combination ((X 0 1 : ℂ) * X 1 2 * X 2 3 * X 3 4 * X 4 5 * X 5 0) * hI6
  have pb : b 0 * b 1 * b 2 * b 3 * b 4 * b 5 =
      -((X 0 1 : ℂ) * X 1 2 * X 2 3 * X 3 4 * X 4 5 * X 5 0) := by
    change (-(Complex.I * (X 0 1 : ℂ))) * (-(Complex.I * X 1 2)) * (-(Complex.I * X 2 3))
      * (-(Complex.I * X 3 4)) * (-(Complex.I * X 4 5)) * (-(Complex.I * X 5 0)) = _
    linear_combination ((X 0 1 : ℂ) * X 1 2 * X 2 3 * X 3 4 * X 4 5 * X 5 0) * hI6
  rw [pa, pb, p0, p1, p2, p3, p4, p5]
  simp only [Phi, S1, S2, sqw, cst, Matrix.cons_val]
  push_cast
  ring

end LabelAverage
