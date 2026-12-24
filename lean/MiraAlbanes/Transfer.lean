import MiraAlbanes.Conjecture66
import MiraAlbanes.Pendant

open Matrix Finset Module Polynomial

namespace LabelAverage

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For a Hermitian matrix the kernel has dimension the multiplicity of the root `0`. -/
theorem finrank_ker_eq_rootMultiplicity {A : Matrix V V ℂ} (hA : A.IsHermitian) :
    finrank ℂ (LinearMap.ker A.mulVecLin) = A.charpoly.rootMultiplicity 0 := by
  classical
  have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have h2 : A.rank = Fintype.card {i // hA.eigenvalues i ≠ 0} := hA.rank_eq_card_non_zero_eigs
  rw [Matrix.rank] at h2
  have h3 : A.charpoly.rootMultiplicity 0 = Fintype.card {i // hA.eigenvalues i = 0} := by
    rw [← count_roots, hA.roots_charpoly_eq_eigenvalues, Multiset.count_map, Fintype.card_subtype]
    simp only [Finset.card, Finset.filter_val]
    congr 1
    refine Multiset.filter_congr fun i _ => ?_
    exact ⟨fun h => by simpa using h.symm, fun h => by simp [h]⟩
  have h4 := Fintype.card_subtype_compl fun i => hA.eigenvalues i = 0
  have h5 := Fintype.card_subtype_le fun i => hA.eigenvalues i = 0
  have h6 : finrank ℂ (V → ℂ) = Fintype.card V := by simp
  have h7 : Fintype.card {i // hA.eigenvalues i ≠ 0} =
      Fintype.card {i // ¬ hA.eigenvalues i = 0} := rfl
  omega

/-- The real skew-adjacency matrix of a labelling. -/
def skewR (G : SimpleGraph V) [DecidableRel G.Adj] {α : Type*} [LinearOrder α] (l : V → α) :
    Matrix V V ℝ := fun u v =>
  if G.Adj u v then (if l u < l v then 1 else if l v < l u then -1 else 0) else 0

omit [Fintype V] [DecidableEq V] in
theorem skewR_skew (G : SimpleGraph V) [DecidableRel G.Adj] {α : Type*} [LinearOrder α] (l : V → α)
    (u v : V) : skewR G l u v = -skewR G l v u := by
  simp only [skewR, G.adj_comm v u]
  by_cases h : G.Adj u v
  · rcases lt_trichotomy (l u) (l v) with h1 | h1 | h1
    · simp [h, h1, h1.not_gt]
    · simp [h1]
    · simp [h, h1, h1.not_gt]
  · simp [h]

omit [Fintype V] in
theorem nmat_const (x : ℂ) (X : Matrix V V ℝ) :
    nmat (fun _ => x) X = x • (1 : Matrix V V ℂ) + Complex.I • X.map (fun r => (r : ℂ)) := by
  rw [nmat, smul_one_eq_diagonal]

theorem avgDet_eq (G : SimpleGraph V) [DecidableRel G.Adj] (x : ℂ) :
    avgDet G x = ((Fintype.card V).factorial : ℂ)⁻¹ *
      ∑ l : V ≃ Fin (Fintype.card V), (nmat (fun _ => x) (skewR G l)).det := by
  have h : ∀ l : V ≃ Fin (Fintype.card V), skewAdj G l = (skewR G l).map (fun r => (r : ℂ)) := by
    intro l; ext u v
    simp only [skewAdj, skewR, map_apply]
    split_ifs <;> simp
  simp only [avgDet, nmat_const, h]

omit [Fintype V] in
theorem nmat_isHermitian {X : Matrix V V ℝ} (hX : ∀ u v, X u v = -X v u) (β : ℝ) :
    (-nmat (fun _ => (β : ℂ)) X).IsHermitian := by
  ext u v
  by_cases h : u = v
  · subst h
    have : X u u = 0 := by linarith [hX u u]
    simp [nmat, this]
  · simp [nmat, diagonal_apply_ne _ h, diagonal_apply_ne _ (Ne.symm h), hX v u]

theorem eval_charpoly_nmat (X : Matrix V V ℝ) (β : ℝ) (t : ℂ) :
    (-nmat (fun _ => (β : ℂ)) X).charpoly.eval t = (nmat (fun _ => t + β) X).det := by
  rw [eval_charpoly]
  congr 1
  ext u v
  by_cases h : u = v
  · subst h; simp [nmat]; ring
  · simp [nmat, diagonal_apply_ne _ h, Matrix.scalar_apply]

theorem finrank_nker_eq {X : Matrix V V ℝ} (hX : ∀ u v, X u v = -X v u) (β : ℝ) :
    finrank ℂ (nker (fun _ => (β : ℂ)) X) =
      (-nmat (fun _ => (β : ℂ)) X).charpoly.rootMultiplicity 0 := by
  rw [← finrank_ker_eq_rootMultiplicity (nmat_isHermitian hX β)]
  have : nker (fun _ => (β : ℂ)) X = LinearMap.ker (-nmat (fun _ => (β : ℂ)) X).mulVecLin := by
    ext f
    simp [neg_mulVec]
  rw [this]

/-- **Transfer.** If the average equals `det (x + i X)`, then the kernel of `β + i X` is at least as large
as the smallest kernel among the labellings. -/
theorem transfer (G : SimpleGraph V) [DecidableRel G.Adj] {X : Matrix V V ℝ}
    (hX : ∀ u v, X u v = -X v u) (h : ∀ x : ℂ, (nmat (fun _ => x) X).det = avgDet G x) (β : ℝ) (m : ℕ)
    (hm : ∀ l : V ≃ Fin (Fintype.card V), m ≤ finrank ℂ (nker (fun _ => (β : ℂ)) (skewR G l))) :
    m ≤ finrank ℂ (nker (fun _ => (β : ℂ)) X) := by
  have hpoly : (-nmat (fun _ => (β : ℂ)) X).charpoly =
      C ((Fintype.card V).factorial : ℂ)⁻¹ *
        ∑ l : V ≃ Fin (Fintype.card V), (-nmat (fun _ => (β : ℂ)) (skewR G l)).charpoly := by
    refine Polynomial.funext fun t => ?_
    rw [eval_charpoly_nmat, h, avgDet_eq, eval_mul, eval_C, eval_finsetSum]
    simp only [eval_charpoly_nmat]
  rw [finrank_nker_eq hX, le_rootMultiplicity_iff (charpoly_monic _).ne_zero, hpoly]
  refine Dvd.dvd.mul_left (Finset.dvd_sum fun l _ => ?_) _
  rw [← le_rootMultiplicity_iff (charpoly_monic _).ne_zero, ← finrank_nker_eq (skewR_skew G l)]
  exact hm l

end LabelAverage
