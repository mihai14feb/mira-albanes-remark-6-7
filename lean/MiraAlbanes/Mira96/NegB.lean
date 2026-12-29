import MiraAlbanes.Mira96.NegA

/-!
# Excluding exactly five resonant centres

The four eigenvectors span a space on which the Hermitian form of `√5 + i X` is negative definite. If all
arm sums on the base are at most `4`, the form is nonnegative on the vectors vanishing at the cycle
vertices `0, 1, 2, 4`. Projecting on these four coordinates shows that every kernel vector vanishes at
`2`.
-/

open Matrix Finset Module

namespace LabelAverage.Mira96

section Linear

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem herm_dot {H : Matrix V V ℂ} (hH : H.IsHermitian) (u w : V → ℂ) :
    star u ⬝ᵥ (H *ᵥ w) = star (H *ᵥ u) ⬝ᵥ w := by
  rw [dotProduct_mulVec, star_mulVec, hH.eq]

theorem orth {H : Matrix V V ℂ} (hH : H.IsHermitian) {v w : V → ℂ} {a b : ℝ}
    (hv : H *ᵥ v = (a : ℂ) • v) (hw : H *ᵥ w = (b : ℂ) • w) (hab : a ≠ b) : star v ⬝ᵥ w = 0 := by
  have e1 : star v ⬝ᵥ (H *ᵥ w) = (b : ℂ) * (star v ⬝ᵥ w) := by
    rw [hw, dotProduct_smul, smul_eq_mul]
  have e2 : star v ⬝ᵥ (H *ᵥ w) = (a : ℂ) * (star v ⬝ᵥ w) := by
    rw [herm_dot hH, hv, star_smul, smul_dotProduct, smul_eq_mul, Complex.star_def,
      Complex.conj_ofReal]
  have e3 : ((b : ℂ) - a) * (star v ⬝ᵥ w) = 0 := by rw [sub_mul, ← e1, ← e2, sub_self]
  have hne : ((b : ℂ) - a) ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast (Ne.symm hab)
  exact (mul_eq_zero.mp e3).resolve_left hne

theorem hform_comb (X : Matrix V V ℝ) (d : V → ℂ) (lam : Fin 4 → ℝ) (v : Fin 4 → V → ℂ)
    (hv : ∀ j, nmat d X *ᵥ v j = (lam j : ℂ) • v j)
    (horth : ∀ i j, i ≠ j → star (v i) ⬝ᵥ v j = 0) (c : Fin 4 → ℂ) :
    hform d X (∑ j, c j • v j) = ∑ j, (star (c j) * c j) * (lam j : ℂ) * (star (v j) ⬝ᵥ v j) := by
  unfold hform
  rw [mulVec_sum, star_sum, sum_dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct_sum, Finset.sum_eq_single i]
  · rw [mulVec_smul, hv, star_smul, smul_dotProduct, dotProduct_smul, dotProduct_smul]
    simp only [smul_eq_mul]
    ring
  · intro j _ hji
    rw [mulVec_smul, hv, star_smul, smul_dotProduct, dotProduct_smul, dotProduct_smul,
      horth i j (Ne.symm hji)]
    simp
  · simp

theorem self_dot (w : V → ℂ) : star w ⬝ᵥ w = ((∑ u, Complex.normSq (w u) : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Complex.star_def, Complex.normSq_eq_conj_mul_self]

theorem self_dot_pos {w : V → ℂ} (hw : w ≠ 0) : 0 < ∑ u, Complex.normSq (w u) := by
  obtain ⟨u, hu⟩ := Function.ne_iff.mp hw
  exact Finset.sum_pos' (fun u _ => Complex.normSq_nonneg _)
    ⟨u, mem_univ u, Complex.normSq_pos.mpr hu⟩

/-- The form is negative definite on the span. -/
theorem comb_neg (X : Matrix V V ℝ) (d : V → ℂ) (lam : Fin 4 → ℝ) (hlam : ∀ j, lam j < 0)
    (v : Fin 4 → V → ℂ) (hv0 : ∀ j, v j ≠ 0) (hv : ∀ j, nmat d X *ᵥ v j = (lam j : ℂ) • v j)
    (horth : ∀ i j, i ≠ j → star (v i) ⬝ᵥ v j = 0) (c : Fin 4 → ℂ)
    (hc : 0 ≤ (hform d X (∑ j, c j • v j)).re) : c = 0 := by
  rw [hform_comb X d lam v hv horth c] at hc
  have e : ∀ j, (star (c j) * c j) * (lam j : ℂ) * (star (v j) ⬝ᵥ v j) =
      ((Complex.normSq (c j) * lam j * ∑ u, Complex.normSq (v j u) : ℝ) : ℂ) := by
    intro j
    rw [self_dot, Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
    push_cast; ring
  simp only [e, Complex.re_sum, Complex.ofReal_re] at hc
  have hneg : ∀ j, Complex.normSq (c j) * lam j * ∑ u, Complex.normSq (v j u) ≤ 0 := fun j =>
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg _) (hlam j).le)
      (self_dot_pos (hv0 j)).le
  have hz : ∀ j, Complex.normSq (c j) * lam j * ∑ u, Complex.normSq (v j u) = 0 := by
    have := (Finset.sum_eq_zero_iff_of_nonpos fun j _ => hneg j).mp
      (le_antisymm (Finset.sum_nonpos fun j _ => hneg j) hc)
    exact fun j => this j (mem_univ j)
  funext j
  have h1 := hz j
  rcases mul_eq_zero.mp h1 with h2 | h2
  · rcases mul_eq_zero.mp h2 with h3 | h3
    · exact Complex.normSq_eq_zero.mp h3
    · exact absurd h3 (hlam j).ne
  · exact absurd h2 (self_dot_pos (hv0 j)).ne'

end Linear

theorem H_herm {W : Matrix Vtx Vtx ℝ} (hW : ∀ u v, W u v = -W v u) :
    (nmat (fun _ => (β : ℂ)) W).IsHermitian := by
  simpa using (nmat_isHermitian hW β).neg

variable {W : Matrix Vtx Vtx ℝ}

/-- Independence of the support on the base. -/
theorem base_indep {Y : Matrix Base Base ℝ} (hY : Weighting (cor (SimpleGraph.cycleGraph 6) marks) Y)
    {g : Base → ℂ} (g0 : g (Sum.inl 0) = 0) (g1 : g (Sum.inl 1) = 0) (g2 : g (Sum.inl 2) = 0)
    (g4 : g (Sum.inl 4) = 0) (u v : Base) : star (g u) * ((Y u v : ℂ) * g v) = 0 := by
  by_cases hu : g u = 0
  · rw [hu]; simp
  by_cases hv : g v = 0
  · rw [hv]; simp
  have hp := hY.isPend
  suffices Y u v = 0 by rw [this]; simp
  rcases u with a | c <;> rcases v with b | c'
  · fin_cases a <;> fin_cases b <;> first
      | exact absurd g0 hu | exact absurd g1 hu | exact absurd g2 hu | exact absurd g4 hu
      | exact absurd g0 hv | exact absurd g1 hv | exact absurd g2 hv | exact absurd g4 hv
      | exact cyc_zero hY _ _ (by decide)
  · rcases centre_cases c' with e | e <;>
      fin_cases a <;> first
        | exact absurd g0 hu | exact absurd g1 hu | exact absurd g2 hu | exact absurd g4 hu
        | exact hp.inl_inr_eq_zero (by rw [e]; decide)
  · rw [hp.skew]
    rcases centre_cases c with e | e <;>
      fin_cases b <;> first
        | exact absurd g0 hv | exact absurd g1 hv | exact absurd g2 hv | exact absurd g4 hv
        | (rw [hp.inl_inr_eq_zero (by rw [e]; decide)]; simp)
  · exact hp.inr_inr c c'

theorem base_form_nonneg {Y : Matrix Base Base ℝ}
    (hY : Weighting (cor (SimpleGraph.cycleGraph 6) marks) Y) (d : Base → ℝ) (hd : ∀ u, 0 ≤ d u)
    {g : Base → ℂ} (g0 : g (Sum.inl 0) = 0) (g1 : g (Sum.inl 1) = 0) (g2 : g (Sum.inl 2) = 0)
    (g4 : g (Sum.inl 4) = 0) : 0 ≤ (hform (fun u => (d u : ℂ)) Y g).re := by
  have e : hform (fun u => (d u : ℂ)) Y g = ∑ u, ((d u * Complex.normSq (g u) : ℝ) : ℂ) := by
    unfold hform
    simp only [dotProduct, nmat_mulVec, Pi.star_apply, mul_add, Finset.mul_sum]
    rw [Finset.sum_add_distrib]
    have hz : ∑ u, ∑ v, star (g u) * (Complex.I * ((Y u v : ℂ) * g v)) = 0 :=
      Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => by
        rw [mul_left_comm, base_indep hY g0 g1 g2 g4 u v, mul_zero]
    rw [hz, add_zero]
    refine Finset.sum_congr rfl fun u _ => ?_
    push_cast
    rw [Complex.normSq_eq_conj_mul_self, ← Complex.star_def]
    ring
  rw [e, Complex.re_sum]
  exact Finset.sum_nonneg fun u _ => by
    rw [Complex.ofReal_re]; exact mul_nonneg (hd u) (Complex.normSq_nonneg _)

/-- Nonnegativity on the kernel of the projection. -/
theorem form_nonneg (h : Weighting G96 W) (h1 : Rig W) (hle : ∀ u, bsum (old W) u ≤ 4)
    {f : Vtx → ℂ} (f0 : f (cyc 0) = 0) (f1 : f (cyc 1) = 0) (f2 : f (cyc 2) = 0) (f4 : f (cyc 4) = 0) :
    0 ≤ (hform (fun _ => (β : ℂ)) W f).re := by
  have hA := h.isPend.re_hform_ge (fun _ => β) (fun _ => β_pos) f
  have eD1 : D1 β W = fun u => ((β - bsum W u / β : ℝ) : ℂ) := funext (D1_eq β)
  have hB := h.old.isPend.re_hform_ge (fun u => β - bsum W u / β)
    (fun c => by rw [h1 c, ← yy]; exact yy_β_pos) (fun u => f (Sum.inl u))
  have eD2 : red (fun u => ((β - bsum W u / β : ℝ) : ℂ)) (old W) =
      fun u => ((β * (4 - bsum (old W) u) / 4 : ℝ) : ℂ) := by
    funext u; rw [← eD1]; exact D2_β h1 u
  rw [eD2] at hB
  have hC := base_form_nonneg h.old.old (fun u => β * (4 - bsum (old W) u) / 4)
    (fun u => by have := hle u; have := β_pos; positivity) (g := fun u => f (Sum.inl (Sum.inl u)))
    f0 f1 f2 f4
  change 0 ≤ (hform (fun u => ((β * (4 - bsum (old W) u) / 4 : ℝ) : ℂ)) (old (old W))
    (fun u => f (Sum.inl (Sum.inl u)))).re at hC
  have hA' : (hform (D1 β W) (old W) fun a => f (Sum.inl a)).re ≤
      (hform (fun _ => (β : ℂ)) W f).re := hA
  rw [eD1] at hA'
  linarith

variable [DecidableRel G96.Adj]

/-- **Five resonant centres are impossible.** -/
theorem not_five (h : Weighting G96 W) (hav : ∀ x : ℂ, (nmat (fun _ => x) W).det = avgDet G96 x)
    (h1 : Rig W) (hle : ∀ u, bsum (old W) u ≤ 4) {f : Vtx → ℂ}
    (hf : f ∈ nker (fun _ => (β : ℂ)) W) (hf2 : f (cyc 2) ≠ 0) : False := by
  obtain ⟨r, v, hr, hrb, hv0, hv⟩ := four_eigen hav
  have hH := H_herm h.skew
  set lam : Fin 4 → ℝ := fun j => β - r j with hlam_def
  have hlam : ∀ j, lam j < 0 := fun j => by simp only [hlam_def]; linarith [hrb j]
  have horth : ∀ i j, i ≠ j → star (v i) ⬝ᵥ v j = 0 := fun i j hij =>
    orth hH (hv i) (hv j) (fun e => hij (hr (by linarith)))
  let idx : Fin 4 → Fin 6 := ![0, 1, 2, 4]
  let P : Matrix (Fin 4) (Fin 4) ℂ := fun i j => v j (cyc (idx i))
  have hPE : ∀ c i, (P *ᵥ c) i = (∑ j, c j • v j) (cyc (idx i)) := by
    intro c i
    simp only [P, mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have key : ∀ g : Vtx → ℂ, (∀ i, g (cyc (idx i)) = 0) → 0 ≤ (hform (fun _ => (β : ℂ)) W g).re :=
    fun g hg => form_nonneg h h1 hle (hg 0) (hg 1) (hg 2) (hg 3)
  have hinj : Function.Injective P.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    refine comb_neg W _ lam hlam v hv0 hv horth c (key _ fun i => ?_)
    rw [← hPE]
    exact congrFun hc i
  obtain ⟨c, hc⟩ := (LinearMap.injective_iff_surjective.mp hinj) (fun i => f (cyc (idx i)))
  have hc' : ∀ i, (f - ∑ j, c j • v j) (cyc (idx i)) = 0 := by
    intro i
    have := congrFun hc i
    simp only [Matrix.mulVecLin_apply] at this
    rw [Pi.sub_apply, ← hPE, this, sub_self]
  have hfz : nmat (fun _ => (β : ℂ)) W *ᵥ f = 0 := mem_nker.mp hf
  have hsame : hform (fun _ => (β : ℂ)) W (f - ∑ j, c j • v j) =
      hform (fun _ => (β : ℂ)) W (∑ j, c j • v j) := by
    unfold hform
    rw [mulVec_sub, hfz, zero_sub, star_sub, sub_dotProduct, dotProduct_neg, dotProduct_neg,
      herm_dot hH f, hfz]
    simp
  have hge := key _ hc'
  rw [hsame] at hge
  have c0 := comb_neg W _ lam hlam v hv0 hv horth c hge
  have := congrFun hc 2
  simp only [Matrix.mulVecLin_apply, c0, mulVec_zero, Pi.zero_apply] at this
  exact hf2 this.symm

end LabelAverage.Mira96
