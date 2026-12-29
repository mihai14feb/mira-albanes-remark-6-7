import MiraAlbanes.Mira96.Graph
import MiraAlbanes.Mira96.DetMod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The two moments at `x = 1`

After removing the arms, `(x² - 1)¹² det (diag (x - b / y) + i Y) = ∏ x (x² - 1 - b) + (x² - 1)² S(x)` with
`S` continuous. Comparing `X` with the labellings for `x > 1` and letting `x → 1` gives the value and the
derivative at `1` of the diagonal products.
-/

open Matrix Finset Module Filter Topology

namespace LabelAverage.Mira96

theorem diag_zero {V : Type*} {G : SimpleGraph V} {Y : Matrix V V ℝ} (h : Weighting G Y) (u : V) :
    Y u u = 0 := by
  have := h.skew u u; linarith

theorem yy_eq {x : ℝ} (hx : x ≠ 0) : yy x = (x ^ 2 - 1) / x := by rw [yy]; field_simp

theorem yy_pos {x : ℝ} (hx1 : 1 < x) : 0 < yy x := by
  rw [yy, sub_pos, div_lt_iff₀ (by linarith)]; nlinarith

theorem gt_one_facts {x : ℝ} (hx1 : 1 < x) : x ≠ 0 ∧ x ^ 2 - 1 ≠ 0 ∧ yy x ≠ 0 :=
  ⟨by linarith, by nlinarith, (yy_pos hx1).ne'⟩

instance : Nonempty Base := ⟨Sum.inl 0⟩

/-- The product of the diagonal entries. -/
def fc (c : Base → ℝ) (y : ℝ) : ℝ := ∏ u, y * (y ^ 2 - 1 - c u)

/-- The entries `i Y`. -/
def Em (Y : Matrix Base Base ℝ) : Matrix Base Base ℂ := fun u v => Complex.I * (Y u v : ℂ)

/-- The diagonal `x (x² - 1 - b)`. -/
def Dx (b : Base → ℝ) (x : ℝ) : Base → ℂ := fun u => (x : ℂ) * ((x : ℂ) ^ 2 - 1 - (b u : ℂ))

theorem det_dmat_nmat (b : Base → ℝ) {Y : Matrix Base Base ℝ} (hY : ∀ u, Y u u = 0) {x : ℝ}
    (hx : x ≠ 0) (hx1 : x ^ 2 - 1 ≠ 0) :
    (dmat (Dx b x) (Em Y) ((x : ℂ) ^ 2 - 1)).det =
      ((x : ℂ) ^ 2 - 1) ^ 12 * (nmat (fun u => ((x - b u / yy x : ℝ) : ℂ)) Y).det := by
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  have hx1' : (x : ℂ) ^ 2 - 1 ≠ 0 := by exact_mod_cast hx1
  have e : dmat (Dx b x) (Em Y) ((x : ℂ) ^ 2 - 1) =
      ((x : ℂ) ^ 2 - 1) • nmat (fun u => ((x - b u / yy x : ℝ) : ℂ)) Y := by
    ext u v
    simp only [dmat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, nmat, Matrix.add_apply,
      Matrix.map_apply]
    by_cases huv : u = v
    · subst huv
      simp only [if_pos rfl, diagonal_apply_eq, hY, Complex.ofReal_zero, mul_zero, add_zero, Dx]
      rw [yy_eq hx]
      push_cast
      field_simp
    · simp [huv, diagonal_apply_ne _ huv, Em]
  rw [e, det_smul, card_base]

theorem prod_Dx (b : Base → ℝ) (x : ℝ) : ∏ u, Dx b x u = (fc b x : ℂ) := by
  simp [Dx, fc]

theorem split (b : Base → ℝ) {Y : Matrix Base Base ℝ} (hY : ∀ u, Y u u = 0) {x : ℝ}
    (hx : x ≠ 0) (hx1 : x ^ 2 - 1 ≠ 0) :
    ((x : ℂ) ^ 2 - 1) ^ 12 * (nmat (fun u => ((x - b u / yy x : ℝ) : ℂ)) Y).det =
      (fc b x : ℂ) + ((x : ℂ) ^ 2 - 1) * ((x : ℂ) ^ 2 - 1) * dcof (Dx b x) (Em Y) ((x : ℂ) ^ 2 - 1) := by
  rw [← det_dmat_nmat b hY hx hx1, det_dmat, prod_Dx]

theorem continuous_dcof (b : Base → ℝ) (Y : Matrix Base Base ℝ) :
    Continuous fun x : ℝ => dcof (Dx b x) (Em Y) ((x : ℂ) ^ 2 - 1) := by
  unfold dcof
  refine continuous_finsetSum _ fun σ _ => ?_
  refine continuous_const.mul (continuous_const.mul (continuous_const.mul ?_))
  refine continuous_finsetProd _ fun k _ => ?_
  simp only [dmat, Matrix.of_apply]
  split_ifs
  · simp only [Dx]; fun_prop
  · fun_prop

theorem hasDerivAt_fc (c : Base → ℝ) (x : ℝ) :
    HasDerivAt (fc c) (∑ u, (∏ v ∈ univ.erase u, x * (x ^ 2 - 1 - c v)) * (3 * x ^ 2 - 1 - c u)) x := by
  have hf : ∀ u ∈ (univ : Finset Base),
      HasDerivAt (fun y => y * (y ^ 2 - 1 - c u)) (3 * x ^ 2 - 1 - c u) x := by
    intro u _
    have := (hasDerivAt_id' x).mul (((hasDerivAt_pow 2 x).sub_const 1).sub_const (c u))
    refine this.congr_deriv ?_
    rw [show ((2 : ℕ) : ℝ) * x ^ (2 - 1) = 2 * x by norm_num]
    ring
  exact HasDerivAt.fun_finsetProd hf

theorem fc_one (c : Base → ℝ) : fc c 1 = ∏ u, -c u := by simp [fc]

theorem deriv_fc_one (c : Base → ℝ) :
    (∑ u, (∏ v ∈ univ.erase u, (1 : ℝ) * (1 ^ 2 - 1 - c v)) * (3 * 1 ^ 2 - 1 - c u)) =
      ∑ u, (∏ v ∈ univ.erase u, -c v) * (2 - c u) := by
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 1
  · exact Finset.prod_congr rfl fun v _ => by ring
  · ring

/-- Vanishing to second order from a factorization on the right of `1`. -/
theorem vanish_two {g T : ℝ → ℝ} {D : ℝ} (hg : HasDerivAt g D 1) (hT : ContinuousAt T 1)
    (h : ∀ x, 1 < x → g x = (x ^ 2 - 1) ^ 2 * T x) : g 1 = 0 ∧ D = 0 := by
  have hev : ∀ᶠ x in 𝓝[Set.Ioi 1] (1 : ℝ), (x ^ 2 - 1) ^ 2 * T x = g x :=
    eventually_nhdsWithin_of_forall fun x (hx : x ∈ Set.Ioi (1 : ℝ)) => (h x hx).symm
  have hc1 : ContinuousAt (fun x : ℝ => (x ^ 2 - 1) ^ 2 * T x) 1 := by
    fun_prop (disch := assumption)
  have g1 : g 1 = 0 := by
    have l1 : Tendsto g (𝓝[Set.Ioi 1] 1) (𝓝 (g 1)) :=
      hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have l2 := (hc1.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))).congr' hev
    have := tendsto_nhds_unique l1 l2
    simpa using this
  refine ⟨g1, ?_⟩
  rw [hasDerivAt_iff_tendsto_slope] at hg
  have hs : Tendsto (slope g 1) (𝓝[Set.Ioi 1] 1) (𝓝 D) :=
    hg.mono_left (nhdsWithin_mono _ fun x (hx : x ∈ Set.Ioi (1 : ℝ)) => ne_of_gt hx)
  have hc2 : ContinuousAt (fun x : ℝ => (x - 1) * (x + 1) ^ 2 * T x) 1 := by
    fun_prop (disch := assumption)
  have hev2 : ∀ᶠ x in 𝓝[Set.Ioi 1] (1 : ℝ), (x - 1) * (x + 1) ^ 2 * T x = slope g 1 x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx1 : x - 1 ≠ 0 := by have : 1 < x := hx; linarith
    rw [slope_def_field, h x hx, g1]
    field_simp
    ring
  have l3 := (hc2.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))).congr' hev2
  have := tendsto_nhds_unique hs l3
  simpa using this

variable [DecidableRel G96.Adj]

theorem base_identity {W : Matrix Vtx Vtx ℝ} (h : Weighting G96 W) (h1 : Rig W)
    (hav : ∀ x : ℂ, (nmat (fun _ => x) W).det = avgDet G96 x) {x : ℝ} (hx : x ≠ 0)
    (hy : yy x ≠ 0) :
    (nmat (D2 x W) (old (old W))).det = ((Fintype.card Vtx).factorial : ℂ)⁻¹ *
      ∑ l : Vtx ≃ Fin (Fintype.card Vtx),
        (nmat (D2 x (skewR G96 l)) (old (old (skewR G96 l)))).det := by
  have hu : ∀ l : Vtx ≃ Fin (Fintype.card Vtx), UnitWeighting G96 (skewR G96 l) :=
    fun l => unitWeighting_skewR _ l.injective
  have e := hav (x : ℂ)
  rw [avgDet_eq, det_D2 h h1 hx hy] at e
  have e2 : ∀ l : Vtx ≃ Fin (Fintype.card Vtx), (nmat (fun _ => (x : ℂ)) (skewR G96 l)).det =
      (x : ℂ) ^ 42 * (yy x : ℂ) ^ 42 *
        (nmat (D2 x (skewR G96 l)) (old (old (skewR G96 l)))).det :=
    fun l => det_D2 (hu l).toWeighting (hu l).rig hx hy
  simp only [e2] at e
  rw [← Finset.mul_sum, mul_left_comm] at e
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  have hy' : (yy x : ℂ) ≠ 0 := by exact_mod_cast hy
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ hx') (pow_ne_zero _ hy')) e

/-- **The two moments.** -/
theorem moments {W : Matrix Vtx Vtx ℝ} (h : Weighting G96 W) (h1 : Rig W)
    (hav : ∀ x : ℂ, (nmat (fun _ => x) W).det = avgDet G96 x) :
    fc (bsum (old W)) 1 = fc (fun u => (arms u : ℝ)) 1 ∧
    ∑ u, (∏ v ∈ univ.erase u, -bsum (old W) v) * (2 - bsum (old W) u) =
      ∑ u, (∏ v ∈ univ.erase u, -(arms v : ℝ)) * (2 - (arms u : ℝ)) := by
  have hu : ∀ l : Vtx ≃ Fin (Fintype.card Vtx), UnitWeighting G96 (skewR G96 l) :=
    fun l => unitWeighting_skewR _ l.injective
  have hNc : ((Fintype.card Vtx).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcard : Fintype.card (Vtx ≃ Fin (Fintype.card Vtx)) = (Fintype.card Vtx).factorial :=
    Fintype.card_equiv (Fintype.equivFin _)
  have hY : ∀ u, old (old W) u u = 0 := diag_zero h.old.old
  have hYl : ∀ l : Vtx ≃ Fin (Fintype.card Vtx), ∀ u, old (old (skewR G96 l)) u u = 0 :=
    fun l => diag_zero (hu l).old.old.toWeighting
  have hbl : ∀ l : Vtx ≃ Fin (Fintype.card Vtx), bsum (old (skewR G96 l)) = fun u => (arms u : ℝ) :=
    fun l => funext fun u => (hu l).bsum_old u
  set b := bsum (old W) with hb
  set b0 : Base → ℝ := fun u => (arms u : ℝ) with hb0
  let Tc : ℝ → ℂ := fun x => ((Fintype.card Vtx).factorial : ℂ)⁻¹ *
      ∑ l : Vtx ≃ Fin (Fintype.card Vtx), dcof (Dx b0 x) (Em (old (old (skewR G96 l)))) ((x : ℂ) ^ 2 - 1) -
    dcof (Dx b x) (Em (old (old W))) ((x : ℂ) ^ 2 - 1)
  have key : ∀ x : ℝ, 1 < x → fc b x - fc b0 x = (x ^ 2 - 1) ^ 2 * (Tc x).re := by
    intro x hx1
    obtain ⟨hx0, hx2, hy⟩ := gt_one_facts hx1
    have e := base_identity h h1 hav hx0 hy
    rw [funext (D2_eq h1 x)] at e
    have e2 : ∀ l : Vtx ≃ Fin (Fintype.card Vtx),
        D2 x (skewR G96 l) = fun u => ((x - b0 u / yy x : ℝ) : ℂ) := by
      intro l; funext u; rw [D2_eq (hu l).rig, hbl l]
    simp only [e2] at e
    have eW := split b hY hx0 hx2
    have el : ∀ l : Vtx ≃ Fin (Fintype.card Vtx),
        ((x : ℂ) ^ 2 - 1) ^ 12 * (nmat (fun u => ((x - b0 u / yy x : ℝ) : ℂ))
          (old (old (skewR G96 l)))).det =
        (fc b0 x : ℂ) + ((x : ℂ) ^ 2 - 1) * ((x : ℂ) ^ 2 - 1) *
          dcof (Dx b0 x) (Em (old (old (skewR G96 l)))) ((x : ℂ) ^ 2 - 1) :=
      fun l => split b0 (hYl l) hx0 hx2
    have e' := congrArg (fun z => ((x : ℂ) ^ 2 - 1) ^ 12 * z) e
    rw [eW, mul_left_comm, Finset.mul_sum] at e'
    simp only [el] at e'
    rw [Finset.sum_add_distrib, Finset.sum_const, card_univ, hcard, nsmul_eq_mul,
      ← Finset.mul_sum] at e'
    have hcN : ((Fintype.card Vtx).factorial : ℂ)⁻¹ * ((Fintype.card Vtx).factorial : ℂ) = 1 :=
      inv_mul_cancel₀ hNc
    have e3 : ((fc b x - fc b0 x : ℝ) : ℂ) = (((x ^ 2 - 1) ^ 2 : ℝ) : ℂ) * Tc x := by
      push_cast
      simp only [Tc]
      linear_combination e' + (fc b0 x : ℂ) * hcN
    have e4 := congrArg Complex.re e3
    rwa [Complex.ofReal_re, Complex.re_ofReal_mul] at e4
  have hTc : ContinuousAt (fun x => (Tc x).re) 1 := by
    have : Continuous fun x => (Tc x).re :=
      Complex.continuous_re.comp ((continuous_const.mul (continuous_finsetSum _ fun l _ =>
        continuous_dcof _ _)).sub (continuous_dcof _ _))
    exact this.continuousAt
  have hg := (hasDerivAt_fc b 1).sub (hasDerivAt_fc b0 1)
  obtain ⟨g1, d1⟩ := vanish_two hg hTc key
  refine ⟨sub_eq_zero.mp g1, ?_⟩
  rw [deriv_fc_one, deriv_fc_one] at d1
  exact sub_eq_zero.mp d1

end LabelAverage.Mira96
