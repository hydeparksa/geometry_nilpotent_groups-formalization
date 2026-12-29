module

public import QINilpotent.PaperII.Rows.LipTest

/-! The product rule for a finite sum of fields weighted by
the same measurable scalar. We keep the ordinary divergence of the
coefficients separate so that it can be tested without the scalar. -/
@[expose] public section
namespace QINilpotent.PaperII.Leaf
open Module Filter Topology Set Metric MeasureTheory NNReal
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ] {s : Set E}
    {a b χ : E → ℝ} {Y Z : E → E} {k l : ℝ≥0} {x : E}
    {ι : Type*} [Fintype ι] {c : ι → E → ℝ} {T : ι → E → E}

noncomputable def defect (c : ι → E → ℝ) (T : ι → E → E) (x : E) :=
  ∑ j, fderiv ℝ (c j) x (T j x)

theorem local_defect (hc : ∀ j, LocallyLipschitz (c j)) (ht : ∀ j, Field (T j)) :
    LocallyIntegrable (defect c T) μ := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  exact integrable_finsetSum _ fun j _ =>
    ((ht j).local_diff (hc j)).integrableOn_isCompact hK

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem mul_local (h : LocallyLipschitz b) (hs : ContDiff ℝ ∞ χ) :
    LocallyLipschitz (fun x => b x * χ x) :=
  (show ContDiff ℝ 1 (fun t : ℝ × ℝ => t.1 * t.2) by fun_prop).locallyLipschitz.comp
    (h.prodMk (hs.of_le (by simp)).locallyLipschitz)

theorem Field.int_product (h : Field Y) (hb : LocallyLipschitz b)
    (hs : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ) :
    Integrable (fun x => fderiv ℝ (fun y => b y * χ y) x (Y x)) μ := by
  have t : HasCompactSupport (fun y => b y * χ y) := hk.mul_left
  apply ((h.local_diff (mul_local hb hs)).integrableOn_isCompact t).integrable_of_forall_notMem_eq_zero
  intro x hx
  rw [fderiv_of_notMem_tsupport ℝ hx]
  rfl

theorem product_rule (hc : ∀ j, LocallyLipschitz (c j)) (ht : ∀ j, Field (T j))
    (hy : Field Y) (ha : Bounded a)
    (rel : ∀ᵐ x ∂μ, Y x = ∑ j, c j x • T j x)
    (h : ∀ j, DivFree μ a (T j)) (hs : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ) :
    (∫ x, a x * fderiv ℝ χ x (Y x) ∂μ) +
      (∫ x, a x * (χ x * defect c T x) ∂μ) = 0 := by
  have ext (j) : (∫ x, a x * fderiv ℝ (fun y => c j y * χ y) x (T j x) ∂μ) = 0 := by
    obtain ⟨K,L⟩ := compact_lip (mul_local (hc j) hs) hk.mul_left
    exact (h j).lipschitz ha (ht j) L hk.mul_left
  have z := Finset.sum_eq_zero (s := Finset.univ) fun j _ => ext j
  rw [← integral_finsetSum _ (fun j _ => ha.mul_int ((ht j).int_product (hc j) hs hk))] at z
  have i : Integrable (fun x => χ x * defect c T x) μ :=
    (local_defect hc ht).integrable_smul_left_of_hasCompactSupport hs.continuous hk
  rw [← integral_add (ha.mul_int (hy.int_diff hs hk)) (ha.mul_int i)]
  refine Eq.trans (integral_congr_ae ?_) z
  filter_upwards [rel,ae_all_iff.mpr fun j => ae_diff (μ := μ) (hc j)] with x hx dx
  rw [hx,map_sum,defect,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fderiv_fun_mul (dx j) (hs.differentiable (by simp) x),map_smul]
  rw [← mul_add]
  rfl

theorem combine (hc : ∀ j, LocallyLipschitz (c j)) (ht : ∀ j, Field (T j))
    (hy : Field Y) (ha : Bounded a)
    (rel : ∀ᵐ x ∂μ, Y x = ∑ j, c j x • T j x)
    (un : ∀ j, DivFree μ 1 (T j)) (uy : DivFree μ 1 Y)
    (h : ∀ j, DivFree μ a (T j)) : DivFree μ a Y := by
  have one : Bounded (1 : E → ℝ) :=
    ⟨measurable_const,1,fun x => by simp⟩
  have z : ∀ᵐ x ∂μ, defect c T x = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (local_defect hc ht) ?_
    intro χ hs hk
    have d := product_rule hc ht hy one rel un hs hk
    rw [uy χ hs hk,zero_add] at d
    simpa only [Pi.one_apply,one_mul,smul_eq_mul] using d
  intro χ hs hk
  have d := product_rule hc ht hy ha rel h hs hk
  have t : (∫ x, a x * (χ x * defect c T x) ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [z] with x hx
    simp [hx]
  rwa [t,add_zero] at d

end QINilpotent.PaperII.Leaf
