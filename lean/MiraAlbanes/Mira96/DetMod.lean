import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Determinants with a common factor off the diagonal

If `M i j = p * E i j` off the diagonal, then `det M = ∏ M i i + p ^ 2 * S` with an explicit `S`, because
every permutation other than the identity moves at least two indices.
-/

open Matrix Finset

namespace LabelAverage.Mira96

/-- A moved index of a permutation. -/
noncomputable def mv {n : Type*} [Nonempty n] (σ : Equiv.Perm n) : n :=
  Classical.epsilon fun i => σ i ≠ i

theorem mv_spec {n : Type*} [Nonempty n] {σ : Equiv.Perm n} (h : σ ≠ 1) : σ (mv σ) ≠ mv σ := by
  have : ∃ i, σ i ≠ i := by
    by_contra hc
    push Not at hc
    exact h (Equiv.ext hc)
  exact Classical.epsilon_spec this

/-- The matrix with diagonal `D` and off-diagonal entries `p * E i j`. -/
def dmat {n R : Type*} [DecidableEq n] [Mul R] (D : n → R) (E : Matrix n n R) (p : R) :
    Matrix n n R := Matrix.of fun i j => if i = j then D i else p * E i j

/-- The cofactor of `p * p`. -/
noncomputable def dcof {n R : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [CommRing R]
    (D : n → R) (E : Matrix n n R) (p : R) : R :=
  ∑ σ ∈ (univ : Finset (Equiv.Perm n)).erase 1,
    ((Equiv.Perm.sign σ : ℤ) : R) * (E (σ (mv σ)) (mv σ) * (E (σ (σ (mv σ))) (σ (mv σ)) *
      ∏ k ∈ ((univ : Finset n).erase (mv σ)).erase (σ (mv σ)), dmat D E p (σ k) k))

theorem det_dmat {n R : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [CommRing R]
    (D : n → R) (E : Matrix n n R) (p : R) :
    (dmat D E p).det = ∏ i, D i + p * p * dcof D E p := by
  rw [Matrix.det_apply, ← Finset.sum_erase_add _ _ (Finset.mem_univ (1 : Equiv.Perm n))]
  have h1 : Equiv.Perm.sign (1 : Equiv.Perm n) • ∏ i, dmat D E p ((1 : Equiv.Perm n) i) i =
      ∏ i, D i := by
    simp [dmat]
  rw [h1, add_comm, dcof, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have hσ1 : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
  have hi := mv_spec hσ1
  have hj : σ (σ (mv σ)) ≠ σ (mv σ) := fun h => hi (σ.injective h)
  have hmem : σ (mv σ) ∈ (univ : Finset n).erase (mv σ) :=
    Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (mv σ)), ← Finset.mul_prod_erase _ _ hmem]
  have e1 : dmat D E p (σ (mv σ)) (mv σ) = p * E (σ (mv σ)) (mv σ) := by simp [dmat, hi]
  have e2 : dmat D E p (σ (σ (mv σ))) (σ (mv σ)) = p * E (σ (σ (mv σ))) (σ (mv σ)) := by
    simp [dmat, hj]
  rw [e1, e2, Units.smul_def, zsmul_eq_mul]
  ring

end LabelAverage.Mira96
