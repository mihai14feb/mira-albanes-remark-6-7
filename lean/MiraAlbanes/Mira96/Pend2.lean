import MiraAlbanes.Pendant

/-!
# More on pendant vertices

Lifting kernel vectors, a kernel bound that counts only the vertices with pendants, and the Hermitian form
after eliminating the pendant vertices (completion of squares).
-/

open Matrix Finset Module

namespace LabelAverage

variable {A : Type*} [Fintype A] [DecidableEq A] {m : A → ℕ} {X : Matrix (Cor A m) (Cor A m) ℝ}

/-- Extension of a vector on `A` by the pendant equations. -/
noncomputable def pext (X : Matrix (Cor A m) (Cor A m) ℝ) (d : Cor A m → ℂ) (g : A → ℂ) :
    Cor A m → ℂ :=
  Sum.elim g fun c => Complex.I * (X (Sum.inl c.1) (Sum.inr c) * g c.1) / d (Sum.inr c)

@[simp] theorem pext_inl (d : Cor A m → ℂ) (g : A → ℂ) (a : A) : pext X d g (Sum.inl a) = g a := rfl

theorem IsPend.pext_mem (h : IsPend X) {d : Cor A m → ℂ} (hd : ∀ c, d (Sum.inr c) ≠ 0) {g : A → ℂ}
    (hg : g ∈ nker (red d X) (X.submatrix Sum.inl Sum.inl)) : pext X d g ∈ nker d X := by
  have hψ : ∀ c : Σ a, Fin (m a), d (Sum.inr c) * pext X d g (Sum.inr c) =
      Complex.I * (X (Sum.inl c.1) (Sum.inr c) * pext X d g (Sum.inl c.1)) := by
    intro c
    change d (Sum.inr c) * (_ / d (Sum.inr c)) = _
    rw [mul_div_cancel₀ _ (hd c)]; rfl
  rw [mem_nker]
  ext (a | c)
  · have := h.red_mulVec hd hψ a
    rw [← this]
    exact congrFun (mem_nker.mp hg) a
  · rw [h.mulVec_inr, hψ c]; simp

/-- If all pendant diagonal entries vanish, the kernel has dimension at least the number of pendant
vertices minus the number of vertices that carry pendants. -/
theorem IsPend.card_le_supp (h : IsPend X) (d : Cor A m → ℂ) (hd : ∀ c, d (Sum.inr c) = 0)
    (S : Finset A) (hS : ∀ a, a ∉ S → m a = 0) :
    Fintype.card (Σ a, Fin (m a)) ≤ finrank ℂ (nker d X) + S.card := by
  let T : ((Σ a, Fin (m a)) → ℂ) →ₗ[ℂ] (S → ℂ) :=
    { toFun := fun g a => ∑ i, (X (Sum.inl a.1) (Sum.inr ⟨a.1, i⟩) : ℂ) * g ⟨a.1, i⟩
      map_add' := by intro g g'; ext a; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by intro r g; ext a; simp [Finset.mul_sum, mul_left_comm] }
  have h1 := LinearMap.finrank_range_add_finrank_ker T
  have h2 : finrank ℂ (LinearMap.range T) ≤ S.card := by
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
        · have hg : ∑ i, (X (Sum.inl a) (Sum.inr ⟨a, i⟩) : ℂ) * g.1 ⟨a, i⟩ = 0 := by
            by_cases ha : a ∈ S
            · exact congrFun (LinearMap.mem_ker.mp g.2) ⟨a, ha⟩
            · have : IsEmpty (Fin (m a)) := by rw [hS a ha]; infer_instance
              simp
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

/-- The Hermitian form of `diag d + i X`. -/
noncomputable def hform {V : Type*} [Fintype V] [DecidableEq V] (d : V → ℂ) (X : Matrix V V ℝ)
    (f : V → ℂ) : ℂ := star f ⬝ᵥ (nmat d X *ᵥ f)

/-- The pendant square. -/
noncomputable def psq (X : Matrix (Cor A m) (Cor A m) ℝ) (r : Cor A m → ℝ) (f : Cor A m → ℂ)
    (c : Σ a, Fin (m a)) : ℂ :=
  f (Sum.inr c) - Complex.I * (X (Sum.inl c.1) (Sum.inr c) : ℂ) * f (Sum.inl c.1) / (r (Sum.inr c) : ℂ)

theorem psq_term (x r : ℝ) (hr : r ≠ 0) (fa fc : ℂ) :
    star fa * (Complex.I * ((x : ℂ) * fc)) + star fc * ((r : ℂ) * fc - Complex.I * ((x : ℂ) * fa)) =
      (r : ℂ) * (star (fc - Complex.I * (x : ℂ) * fa / (r : ℂ)) *
        (fc - Complex.I * (x : ℂ) * fa / (r : ℂ))) - star fa * ((x : ℂ) ^ 2 / (r : ℂ) * fa) := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hs : star (fc - Complex.I * (x : ℂ) * fa / (r : ℂ)) =
      star fc + Complex.I * (x : ℂ) * star fa / (r : ℂ) := by
    simp only [star_sub, star_div₀, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [hs]
  field_simp
  linear_combination ((x : ℂ) ^ 2 * star fa * fa) * Complex.I_sq

/-- **Completion of squares.** -/
theorem IsPend.hform_eq (h : IsPend X) (r : Cor A m → ℝ) (hr : ∀ c, r (Sum.inr c) ≠ 0)
    (f : Cor A m → ℂ) :
    hform (fun u => (r u : ℂ)) X f =
      (∑ c, (r (Sum.inr c) : ℂ) * (star (psq X r f c) * psq X r f c)) +
        hform (red (fun u => (r u : ℂ)) X) (X.submatrix Sum.inl Sum.inl) (fun a => f (Sum.inl a)) := by
  simp only [hform, dotProduct, Fintype.sum_sum_type, Pi.star_apply]
  simp only [h.mulVec_inl, h.mulVec_inr, nmat_mulVec, red, Fintype.sum_sigma, submatrix_apply]
  have key : ∀ a, (∑ i : Fin (m a), star (f (Sum.inl a)) * (Complex.I *
        ((X (Sum.inl a) (Sum.inr ⟨a, i⟩) : ℂ) * f (Sum.inr ⟨a, i⟩)))) +
      ∑ i : Fin (m a), star (f (Sum.inr ⟨a, i⟩)) * ((r (Sum.inr ⟨a, i⟩) : ℂ) * f (Sum.inr ⟨a, i⟩) -
        Complex.I * ((X (Sum.inl a) (Sum.inr ⟨a, i⟩) : ℂ) * f (Sum.inl a))) =
      (∑ i : Fin (m a), (r (Sum.inr ⟨a, i⟩) : ℂ) *
        (star (psq X r f ⟨a, i⟩) * psq X r f ⟨a, i⟩)) -
      ∑ i : Fin (m a), star (f (Sum.inl a)) * ((X (Sum.inl a) (Sum.inr ⟨a, i⟩) : ℂ) ^ 2 /
        (r (Sum.inr ⟨a, i⟩) : ℂ) * f (Sum.inl a)) := by
    intro a
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact psq_term _ _ (hr _) _ _
  have e1 : ∀ a, star (f (Sum.inl a)) * ((r (Sum.inl a) : ℂ) * f (Sum.inl a) +
        Complex.I * ∑ b, (X (Sum.inl a) (Sum.inl b) : ℂ) * f (Sum.inl b) +
        Complex.I * ∑ i, (X (Sum.inl a) (Sum.inr ⟨a, i⟩) : ℂ) * f (Sum.inr ⟨a, i⟩)) =
      star (f (Sum.inl a)) * (((r (Sum.inl a) : ℂ) -
        ∑ i, (X (Sum.inl a) (Sum.inr ⟨a, i⟩) : ℂ) ^ 2 / (r (Sum.inr ⟨a, i⟩) : ℂ)) * f (Sum.inl a) +
        Complex.I * ∑ b, (X (Sum.inl a) (Sum.inl b) : ℂ) * f (Sum.inl b)) +
      ((∑ i : Fin (m a), star (f (Sum.inl a)) * (Complex.I *
        ((X (Sum.inl a) (Sum.inr ⟨a, i⟩) : ℂ) * f (Sum.inr ⟨a, i⟩)))) +
      ∑ i : Fin (m a), star (f (Sum.inl a)) * ((X (Sum.inl a) (Sum.inr ⟨a, i⟩) : ℂ) ^ 2 /
        (r (Sum.inr ⟨a, i⟩) : ℂ) * f (Sum.inl a))) := by
    intro a
    simp only [Finset.mul_sum, Finset.sum_mul, sub_mul, mul_add, mul_sub, Finset.sum_sub_distrib]
    ring
  simp only [e1, Finset.sum_add_distrib]
  have e2 : ∀ a, (∑ i : Fin (m a), star (f (Sum.inl a)) * (Complex.I *
        ((X (Sum.inl a) (Sum.inr ⟨a, i⟩) : ℂ) * f (Sum.inr ⟨a, i⟩)))) =
      (∑ i : Fin (m a), (r (Sum.inr ⟨a, i⟩) : ℂ) *
        (star (psq X r f ⟨a, i⟩) * psq X r f ⟨a, i⟩)) -
      ∑ i : Fin (m a), star (f (Sum.inl a)) * ((X (Sum.inl a) (Sum.inr ⟨a, i⟩) : ℂ) ^ 2 /
        (r (Sum.inr ⟨a, i⟩) : ℂ) * f (Sum.inl a)) -
      ∑ i : Fin (m a), star (f (Sum.inr ⟨a, i⟩)) * ((r (Sum.inr ⟨a, i⟩) : ℂ) * f (Sum.inr ⟨a, i⟩) -
        Complex.I * ((X (Sum.inl a) (Sum.inr ⟨a, i⟩) : ℂ) * f (Sum.inl a))) := by
    intro a
    linear_combination key a
  simp only [e2, Finset.sum_sub_distrib]
  ring

/-- The pendant squares have nonnegative real part when the pendant diagonal entries are positive. -/
theorem IsPend.re_hform_ge (h : IsPend X) (r : Cor A m → ℝ) (hr : ∀ c, 0 < r (Sum.inr c))
    (f : Cor A m → ℂ) :
    (hform (red (fun u => (r u : ℂ)) X) (X.submatrix Sum.inl Sum.inl) (fun a => f (Sum.inl a))).re ≤
      (hform (fun u => (r u : ℂ)) X f).re := by
  rw [h.hform_eq r (fun c => (hr c).ne') f, Complex.add_re]
  have : 0 ≤ (∑ c, (r (Sum.inr c) : ℂ) * (star (psq X r f c) * psq X r f c)).re := by
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun c _ => ?_
    have e : star (psq X r f c) * psq X r f c = (Complex.normSq (psq X r f c) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    rw [e, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (hr c).le (Complex.normSq_nonneg _)
  linarith

end LabelAverage
