import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

open Matrix Finset Module

namespace LabelAverage

/-- `A` with `m a` pendant vertices attached to every `a`. -/
abbrev Cor (A : Type*) (m : A → ℕ) := A ⊕ (Σ a, Fin (m a))

instance instDecidableEqCor {A : Type*} [DecidableEq A] {m : A → ℕ} : DecidableEq (Cor A m) :=
  inferInstanceAs (DecidableEq (A ⊕ (Σ a, Fin (m a))))

instance instFintypeCor {A : Type*} [Fintype A] {m : A → ℕ} : Fintype (Cor A m) :=
  inferInstanceAs (Fintype (A ⊕ (Σ a, Fin (m a))))

/-- `diag d + i X`. -/
noncomputable def nmat {V : Type*} [DecidableEq V] (d : V → ℂ) (X : Matrix V V ℝ) : Matrix V V ℂ :=
  diagonal d + Complex.I • X.map (fun r => (r : ℂ))

theorem nmat_mulVec {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℂ) (X : Matrix V V ℝ)
    (f : V → ℂ) (u : V) :
    (nmat d X *ᵥ f) u = d u * f u + Complex.I * ∑ v, (X u v : ℂ) * f v := by
  rw [nmat, add_mulVec, Pi.add_apply, mulVec_diagonal, smul_mulVec, Pi.smul_apply, smul_eq_mul]
  rfl

section Pendant

variable {A : Type*} [Fintype A] [DecidableEq A] {m : A → ℕ}

/-- A skew matrix on `Cor A m` in which the pendant vertices see exactly their parents. -/
structure IsPend (X : Matrix (Cor A m) (Cor A m) ℝ) : Prop where
  skew : ∀ u v, X u v = -X v u
  inr_inr : ∀ c c', X (Sum.inr c) (Sum.inr c') = 0
  inl_inr : ∀ a c, X (Sum.inl a) (Sum.inr c) ≠ 0 ↔ a = c.1

/-- The diagonal left on `A` after eliminating the pendant vertices. -/
noncomputable def red (d : Cor A m → ℂ) (X : Matrix (Cor A m) (Cor A m) ℝ) : A → ℂ := fun a =>
  d (Sum.inl a) - ∑ i, (X (Sum.inl a) (Sum.inr ⟨a, i⟩) : ℂ) ^ 2 / d (Sum.inr ⟨a, i⟩)

variable {X : Matrix (Cor A m) (Cor A m) ℝ}

theorem IsPend.inl_inr_eq_zero (h : IsPend X) {a : A} {c : Σ a, Fin (m a)} (hac : a ≠ c.1) :
    X (Sum.inl a) (Sum.inr c) = 0 := by
  by_contra h0
  exact hac ((h.inl_inr a c).mp h0)

theorem IsPend.mulVec_inr (h : IsPend X) (d : Cor A m → ℂ) (f : Cor A m → ℂ) (c : Σ a, Fin (m a)) :
    (nmat d X *ᵥ f) (Sum.inr c) = d (Sum.inr c) * f (Sum.inr c)
      - Complex.I * (X (Sum.inl c.1) (Sum.inr c) * f (Sum.inl c.1)) := by
  rw [nmat_mulVec, Fintype.sum_sum_type, Finset.sum_eq_single c.1, Finset.sum_eq_zero, h.skew]
  · push_cast; ring
  · intro c' _; simp [h.inr_inr]
  · intro a _ ha; rw [h.skew, h.inl_inr_eq_zero ha]; simp
  · simp

theorem IsPend.mulVec_inl (h : IsPend X) (d : Cor A m → ℂ) (f : Cor A m → ℂ) (a : A) :
    (nmat d X *ᵥ f) (Sum.inl a) = d (Sum.inl a) * f (Sum.inl a)
      + Complex.I * ∑ b, (X (Sum.inl a) (Sum.inl b) : ℂ) * f (Sum.inl b)
      + Complex.I * ∑ i, (X (Sum.inl a) (Sum.inr ⟨a, i⟩) : ℂ) * f (Sum.inr ⟨a, i⟩) := by
  have key : ∑ c : Σ a, Fin (m a), (X (Sum.inl a) (Sum.inr c) : ℂ) * f (Sum.inr c) =
      ∑ i, (X (Sum.inl a) (Sum.inr ⟨a, i⟩) : ℂ) * f (Sum.inr ⟨a, i⟩) := by
    rw [Fintype.sum_sigma, Finset.sum_eq_single a]
    · intro b _ hb
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [h.inl_inr_eq_zero (c := ⟨b, i⟩) (Ne.symm hb)]; simp
    · simp
  rw [nmat_mulVec, Fintype.sum_sum_type, key]
  ring

/-- Eliminating the pendant vertices from the determinant. -/
theorem IsPend.det_eq (h : IsPend X) (d : Cor A m → ℂ) (hd : ∀ c, d (Sum.inr c) ≠ 0) :
    (nmat d X).det = (∏ c, d (Sum.inr c)) * (nmat (red d X) (X.submatrix Sum.inl Sum.inl)).det := by
  let D : Matrix (Σ a, Fin (m a)) (Σ a, Fin (m a)) ℂ := diagonal fun c => d (Sum.inr c)
  let Bk : Matrix A (Σ a, Fin (m a)) ℂ := fun a c => Complex.I * X (Sum.inl a) (Sum.inr c)
  let Ck : Matrix (Σ a, Fin (m a)) A ℂ := fun c a => Complex.I * X (Sum.inr c) (Sum.inl a)
  let Ak : Matrix A A ℂ := nmat (fun a => d (Sum.inl a)) (X.submatrix Sum.inl Sum.inl)
  let iD : Invertible D := ⟨diagonal fun c => (d (Sum.inr c))⁻¹, by
    simp [D, diagonal_mul_diagonal, inv_mul_cancel₀ (hd _)], by
    simp [D, diagonal_mul_diagonal, mul_inv_cancel₀ (hd _)]⟩
  have e : nmat d X = fromBlocks Ak Bk Ck D := by
    ext (a | c) (b | c')
    · simp [Ak, nmat, diagonal_apply]
    · change nmat d X (Sum.inl a) (Sum.inr c') = Bk a c'
      simp [Bk, nmat]
    · change nmat d X (Sum.inr c) (Sum.inl b) = Ck c b
      simp [Ck, nmat]
    · simp [D, nmat, diagonal_apply, h.inr_inr]
  have hinv : (⅟D : Matrix _ _ ℂ) = diagonal fun c => (d (Sum.inr c))⁻¹ := rfl
  have hB : ∀ a c, (Bk * diagonal fun c => (d (Sum.inr c))⁻¹) a c =
      Complex.I * X (Sum.inl a) (Sum.inr c) * (d (Sum.inr c))⁻¹ := fun a c => by
    rw [mul_diagonal]
  rw [e, det_fromBlocks₂₂, det_diagonal]
  congr 2
  ext a b
  rw [hinv, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single a]
  · by_cases hab : a = b
    · subst hab
      simp only [Ak, nmat, Matrix.add_apply, diagonal_apply_eq, red, hB, Ck]
      rw [add_sub_right_comm]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h.skew (Sum.inr ⟨a, i⟩)]
      push_cast
      linear_combination (-(X (Sum.inl a) (Sum.inr ⟨a, i⟩) : ℂ) ^ 2 * (d (Sum.inr ⟨a, i⟩))⁻¹)
        * Complex.I_mul_I
    · rw [Finset.sum_eq_zero, sub_zero]
      · simp [Ak, nmat, diagonal_apply_ne _ hab]
      · intro i _
        have : X (Sum.inr ⟨a, i⟩) (Sum.inl b) = 0 := by
          rw [h.skew, h.inl_inr_eq_zero (c := ⟨a, i⟩) (Ne.symm hab), neg_zero]
        simp [Ck, this]
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hB, h.inl_inr_eq_zero (c := ⟨a', i⟩) (Ne.symm ha')]; simp
  · simp

/-- The kernel of `diag d + i X`. -/
noncomputable abbrev nker {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℂ) (X : Matrix V V ℝ) :
    Submodule ℂ (V → ℂ) := LinearMap.ker (nmat d X).mulVecLin

theorem mem_nker {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℂ} {X : Matrix V V ℝ}
    {f : V → ℂ} : f ∈ nker d X ↔ nmat d X *ᵥ f = 0 := by simp [nker]

theorem IsPend.nker_inr (h : IsPend X) {d : Cor A m → ℂ} {f : Cor A m → ℂ} (hf : f ∈ nker d X)
    (c : Σ a, Fin (m a)) :
    d (Sum.inr c) * f (Sum.inr c) = Complex.I * (X (Sum.inl c.1) (Sum.inr c) * f (Sum.inl c.1)) := by
  have := congrFun (mem_nker.mp hf) (Sum.inr c)
  rw [h.mulVec_inr] at this
  exact sub_eq_zero.mp this

/-- The value of the reduced matrix, for a vector satisfying the pendant equations. -/
theorem IsPend.red_mulVec (h : IsPend X) {d : Cor A m → ℂ} (hd : ∀ c, d (Sum.inr c) ≠ 0)
    {f : Cor A m → ℂ}
    (hf : ∀ c : Σ a, Fin (m a), d (Sum.inr c) * f (Sum.inr c) =
      Complex.I * (X (Sum.inl c.1) (Sum.inr c) * f (Sum.inl c.1))) (a : A) :
    (nmat (red d X) (X.submatrix Sum.inl Sum.inl) *ᵥ fun b => f (Sum.inl b)) a =
      (nmat d X *ᵥ f) (Sum.inl a) := by
  rw [h.mulVec_inl, nmat_mulVec, red, sub_mul, Finset.sum_mul]
  have : Complex.I * ∑ i, (X (Sum.inl a) (Sum.inr ⟨a, i⟩) : ℂ) * f (Sum.inr ⟨a, i⟩) =
      -∑ i, (X (Sum.inl a) (Sum.inr ⟨a, i⟩) : ℂ) ^ 2 / d (Sum.inr ⟨a, i⟩) * f (Sum.inl a) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : f (Sum.inr ⟨a, i⟩) =
        Complex.I * (X (Sum.inl a) (Sum.inr ⟨a, i⟩) * f (Sum.inl a)) / d (Sum.inr ⟨a, i⟩) := by
      rw [eq_div_iff (hd _), mul_comm]; exact hf ⟨a, i⟩
    rw [h1]
    linear_combination ((X (Sum.inl a) (Sum.inr ⟨a, i⟩) : ℂ) ^ 2 * f (Sum.inl a)
      * (d (Sum.inr ⟨a, i⟩))⁻¹) * Complex.I_mul_I
  rw [this]
  simp only [submatrix_apply]
  ring

/-- Eliminating pendant vertices with nonzero diagonal does not change the dimension of the kernel. -/
theorem IsPend.finrank_nker (h : IsPend X) (d : Cor A m → ℂ) (hd : ∀ c, d (Sum.inr c) ≠ 0) :
    finrank ℂ (nker d X) = finrank ℂ (nker (red d X) (X.submatrix Sum.inl Sum.inl)) := by
  apply le_antisymm
  · let φ : nker d X →ₗ[ℂ] nker (red d X) (X.submatrix Sum.inl Sum.inl) :=
      LinearMap.codRestrict _ ((LinearMap.funLeft ℂ ℂ Sum.inl).comp (nker d X).subtype) (by
        intro f
        rw [mem_nker]
        ext a
        have := h.red_mulVec hd (fun c => h.nker_inr f.2 c) a
        rw [mem_nker.mp f.2] at this
        exact this)
    refine LinearMap.finrank_le_finrank_of_injective (f := φ) ?_
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have h1 : ∀ a, f.1 (Sum.inl a) = 0 := fun a => congrFun (congrArg Subtype.val hf) a
    ext (a | c)
    · exact h1 a
    · have := h.nker_inr f.2 c
      rw [h1] at this
      simpa [hd c] using this
  · let ψ : (A → ℂ) →ₗ[ℂ] (Cor A m → ℂ) :=
      { toFun := fun g => Sum.elim g fun c =>
          Complex.I * (X (Sum.inl c.1) (Sum.inr c) * g c.1) / d (Sum.inr c)
        map_add' := by
          intro g g'; ext (a | c)
          · simp
          · simp; ring
        map_smul' := by
          intro r g; ext (a | c)
          · simp
          · simp; ring }
    have hψ : ∀ g, ∀ c : Σ a, Fin (m a), d (Sum.inr c) * ψ g (Sum.inr c) =
        Complex.I * (X (Sum.inl c.1) (Sum.inr c) * ψ g (Sum.inl c.1)) := by
      intro g c
      change d (Sum.inr c) * (_ / d (Sum.inr c)) = _
      rw [mul_div_cancel₀ _ (hd c)]; rfl
    let φ : nker (red d X) (X.submatrix Sum.inl Sum.inl) →ₗ[ℂ] nker d X :=
      LinearMap.codRestrict _ (ψ.comp (Submodule.subtype _)) (by
        intro g
        rw [mem_nker]
        ext (a | c)
        · have := h.red_mulVec hd (hψ g.1) a
          rw [LinearMap.comp_apply, Submodule.subtype_apply, ← this]
          exact congrFun (mem_nker.mp g.2) a
        · rw [LinearMap.comp_apply, Submodule.subtype_apply, h.mulVec_inr, hψ g.1 c]
          simp)
    refine LinearMap.finrank_le_finrank_of_injective (f := φ) ?_
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    ext a
    exact congrFun (congrArg Subtype.val hg) (Sum.inl a)

/-- If all pendant diagonal entries vanish, the kernel is large. -/
theorem IsPend.card_le (h : IsPend X) (d : Cor A m → ℂ) (hd : ∀ c, d (Sum.inr c) = 0) :
    Fintype.card (Σ a, Fin (m a)) ≤ finrank ℂ (nker d X) + Fintype.card A := by
  let T : ((Σ a, Fin (m a)) → ℂ) →ₗ[ℂ] (A → ℂ) :=
    { toFun := fun g a => ∑ i, (X (Sum.inl a) (Sum.inr ⟨a, i⟩) : ℂ) * g ⟨a, i⟩
      map_add' := by intro g g'; ext a; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by intro r g; ext a; simp [Finset.mul_sum, mul_left_comm] }
  have h1 := LinearMap.finrank_range_add_finrank_ker T
  have h2 : finrank ℂ (LinearMap.range T) ≤ Fintype.card A := by
    have := Submodule.finrank_le (LinearMap.range T)
    simpa using this
  have h3 : finrank ℂ (LinearMap.ker T) ≤ finrank ℂ (nker d X) := by
    let ψ : ((Σ a, Fin (m a)) → ℂ) →ₗ[ℂ] (Cor A m → ℂ) :=
      { toFun := fun g => Sum.elim 0 g
        map_add' := by intro g g'; ext (a | c) <;> simp
        map_smul' := by intro r g; ext (a | c) <;> simp }
    let φ : LinearMap.ker T →ₗ[ℂ] nker d X :=
      LinearMap.codRestrict _ (ψ.comp (Submodule.subtype _)) (by
        intro g
        rw [mem_nker]
        ext (a | c)
        · have hg : ∑ i, (X (Sum.inl a) (Sum.inr ⟨a, i⟩) : ℂ) * g.1 ⟨a, i⟩ = 0 :=
            congrFun (LinearMap.mem_ker.mp g.2) a
          rw [h.mulVec_inl]
          simp [ψ, hg]
        · rw [h.mulVec_inr]
          simp [ψ, hd])
    refine LinearMap.finrank_le_finrank_of_injective (f := φ) ?_
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    ext c
    exact congrFun (congrArg Subtype.val hg) (Sum.inr c)
  have h4 : finrank ℂ ((Σ a, Fin (m a)) → ℂ) = Fintype.card (Σ a, Fin (m a)) := by simp
  omega

/-- A subspace on which finitely many coordinates determine the vector has small dimension. -/
theorem finrank_le_card_of_coords {V : Type*} [Fintype V] (K : Submodule ℂ (V → ℂ)) (J : Finset V)
    (hJ : ∀ f ∈ K, (∀ j ∈ J, f j = 0) → f = 0) : finrank ℂ K ≤ J.card := by
  let φ : K →ₗ[ℂ] (J → ℂ) := (LinearMap.funLeft ℂ ℂ (Subtype.val : J → V)).comp K.subtype
  have : finrank ℂ K ≤ finrank ℂ (J → ℂ) := by
    refine LinearMap.finrank_le_finrank_of_injective (f := φ) ?_
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    exact Subtype.ext (hJ f.1 f.2 fun j hj => congrFun hf ⟨j, hj⟩)
  simpa using this

/-- **Pendant lemma.** If every vertex has at least three pendant vertices and the kernel is as large as
in the fully resonant case, then every pendant diagonal entry vanishes. -/
theorem IsPend.resonant (h : IsPend X) (d : Cor A m → ℂ) (hm : ∀ a, 3 ≤ m a)
    (hK : Fintype.card (Σ a, Fin (m a)) ≤ finrank ℂ (nker d X) + Fintype.card A) :
    ∀ c, d (Sum.inr c) = 0 := by
  classical
  let R : ∀ a, Finset (Fin (m a)) := fun a => univ.filter fun i => d (Sum.inr ⟨a, i⟩) = 0
  let J' : A → Finset (Cor A m) := fun a =>
    if hR : (R a).Nonempty then
      ((R a).erase hR.choose).image fun i => (Sum.inr ⟨a, i⟩ : Cor A m)
    else {Sum.inl a}
  let J : Finset (Cor A m) := univ.biUnion J'
  have hJ : ∀ f ∈ nker d X, (∀ j ∈ J, f j = 0) → f = 0 := by
    intro f hf hz
    have hz' : ∀ a, ∀ j ∈ J' a, f j = 0 := fun a j hj =>
      hz j (mem_biUnion.mpr ⟨a, mem_univ a, hj⟩)
    have h1 : ∀ a, f (Sum.inl a) = 0 := by
      intro a
      by_cases hR : (R a).Nonempty
      · have h2 : d (Sum.inr ⟨a, hR.choose⟩) = 0 := (mem_filter.mp hR.choose_spec).2
        have h3 := h.nker_inr hf ⟨a, hR.choose⟩
        rw [h2, zero_mul] at h3
        have h4 : X (Sum.inl a) (Sum.inr ⟨a, hR.choose⟩) ≠ 0 := (h.inl_inr _ _).mpr rfl
        have h5 := (mul_eq_zero.mp h3.symm).resolve_left Complex.I_ne_zero
        exact (mul_eq_zero.mp h5).resolve_left (by exact_mod_cast h4)
      · exact hz' a _ (by simp [J', hR])
    have h6 : ∀ c : Σ a, Fin (m a), d (Sum.inr c) ≠ 0 → f (Sum.inr c) = 0 := by
      intro c hc
      have := h.nker_inr hf c
      rw [h1] at this
      simpa [hc] using this
    have h7 : ∀ a, ∀ i, f (Sum.inr ⟨a, i⟩) = 0 := by
      intro a i
      by_cases hi : d (Sum.inr ⟨a, i⟩) = 0
      swap
      · exact h6 _ hi
      have hR : (R a).Nonempty := ⟨i, by simp [R, hi]⟩
      have h8 : ∀ j, j ≠ hR.choose → f (Sum.inr ⟨a, j⟩) = 0 := by
        intro j hj
        by_cases hdj : d (Sum.inr ⟨a, j⟩) = 0
        · refine hz' a _ ?_
          simp only [J', hR, dif_pos]
          exact mem_image_of_mem _ (mem_erase.mpr ⟨hj, by simp [R, hdj]⟩)
        · exact h6 _ hdj
      by_cases hij : i = hR.choose
      swap
      · exact h8 i hij
      have h9 := congrFun (mem_nker.mp hf) (Sum.inl a)
      rw [h.mulVec_inl, h1, Finset.sum_eq_zero (fun b _ => by rw [h1, mul_zero]),
        Finset.sum_eq_single hR.choose (fun j _ hj => by rw [h8 j hj, mul_zero]) (by simp)] at h9
      have h4 : X (Sum.inl a) (Sum.inr ⟨a, hR.choose⟩) ≠ 0 := (h.inl_inr _ _).mpr rfl
      have h4' : (X (Sum.inl a) (Sum.inr ⟨a, hR.choose⟩) : ℂ) ≠ 0 := by exact_mod_cast h4
      rw [hij]
      simpa [Complex.I_ne_zero, h4'] using h9
    ext (a | c)
    · exact h1 a
    · exact h7 c.1 c.2
  have hcard := finrank_le_card_of_coords _ J hJ
  have h1 : J.card ≤ ∑ a, (J' a).card := card_biUnion_le
  have h2 : ∀ a, (J' a).card + 1 ≤ m a ∧ ((J' a).card + 1 = m a → (R a).card = m a) := by
    intro a
    have hRle : (R a).card ≤ m a := by simpa using card_le_univ (R a)
    by_cases hR : (R a).Nonempty
    · have h3 : (J' a).card ≤ (R a).card - 1 := by
        simp only [J', hR, dif_pos]
        exact card_image_le.trans (card_erase_of_mem hR.choose_spec).le
      have h4 : 0 < (R a).card := hR.card_pos
      omega
    · have h3 : (J' a).card = 1 := by simp [J', hR]
      have := hm a
      omega
  have h3 : ∑ a, m a ≤ ∑ a, ((J' a).card + 1) := by
    rw [Finset.sum_add_distrib]
    simp only [Fintype.card_sigma, Fintype.card_fin] at hK
    simp only [sum_const, card_univ, smul_eq_mul, mul_one]
    omega
  have h4 : ∀ a, (J' a).card + 1 = m a := by
    have := (Finset.sum_eq_sum_iff_of_le fun a (_ : a ∈ univ) => (h2 a).1).mp
      (le_antisymm (Finset.sum_le_sum fun a _ => (h2 a).1) h3)
    exact fun a => this a (mem_univ a)
  rintro ⟨a, i⟩
  have h5 : R a = univ := by
    apply (Finset.card_eq_iff_eq_univ _).mp
    simpa using (h2 a).2 (h4 a)
  have : i ∈ R a := by rw [h5]; exact mem_univ i
  exact (mem_filter.mp this).2

end Pendant

end LabelAverage
