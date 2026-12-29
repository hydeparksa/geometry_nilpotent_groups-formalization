module

public import QINilpotent.PaperII.ShortGrowth.Source

/-! Relative horizontal differentiation over a regular point. Only the product with the signed Jacobian needs to be locally integrable. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Complex Weak Stratified Fibres Admissible
variable {G L V : Type*}
    [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [LocallyCompactSpace G] {B : G ≃ G}
    {J K : ℝ≥0} {F : G → G} {C : ℝ}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] [FiniteDimensional ℝ V]
    {T : ℂ →L[ℝ] V} {u z : ℂ} {n k : ℕ} {m r : G → ℂ}
variable {s : Set G} {x : G} {v : V} {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {b : G → A}

noncomputable def back (H : Stratified e D i c) (F : G → G) (x : G) (v : V) :=
  (signed e D F x)⁻¹ • H.cofactorField F v x

noncomputable def relativeD (H : Stratified e D i c) (F : G → G) (b : G → A)
    (x : G) (v : V) := diff e i b x (back H F x v)

noncomputable def twist (H : Stratified e D i c) (F : G → G) (T : ℂ →L[ℝ] V)
    (m : G → ℂ) (x : G) := relativeD H F m x (T I) - I • relativeD H F m x (T 1)

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [FiniteDimensional ℝ V] in
theorem block_back (H : Stratified e D i c) (l : LocallyLipschitz F)
    (h : signed e D F x ≠ 0) (v : V) : H.pansuBlock F x (back H F x v) = v := by
  rw [back,map_smul,H.block_cofactor l,inv_smul_smul₀ h]

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [LocallyCompactSpace G] [IsIsometricSMul G G] in
theorem signed_relative (H : Stratified e D i c) (b : G → A) (v : V)
    (h : signed e D F x ≠ 0) :
    signed e D F x • relativeD H F b x v = diff e i b x (H.cofactorField F v x) := by
  rw [relativeD,back,map_smul,smul_inv_smul₀ h]

variable [FiniteDimensional ℝ A]

theorem field_integrable (H : Stratified e D i c) (μ : Measure G) [IsHaarMeasure μ]
    (l : LocallyLipschitz F) (a : LocallyLipschitz b) (v : V) :
    LocallyIntegrable (fun x => diff e i b x (H.cofactorField F v x)) μ := by
  let w := finBasis ℝ V
  have eq (x) : diff e i b x (H.cofactorField F v x) =
      ∑ j, w.coord j (H.cofactorField F v x) • Stratified.slope e (i (w j)) b x := by
    conv_lhs => rw [← w.sum_repr (H.cofactorField F v x),_root_.map_sum]
    simp only [map_smul,w,diff_basis,Basis.coord_apply]
  simp_rw [eq]
  refine locallyIntegrable_finsetSum _ fun j _ => ?_
  exact (((component (H.cofactor_field μ l v) j).pair (slope_field H μ a (w j))).postcomp
    (P := fun z => z.1 • z.2) (by fun_prop)).integrable

theorem relative_measurable (H : Stratified e D i c) (μ : Measure G) [IsHaarMeasure μ]
    (l : LocallyLipschitz F) (a : LocallyLipschitz b) (v : V) :
    AEStronglyMeasurable (fun x => relativeD H F b x v) μ := by
  simp only [relativeD,back,map_smul]
  exact (signed_local H μ l).aestronglyMeasurable.inv₀.smul
    (field_integrable H μ l a v).aestronglyMeasurable

theorem AreaMap.relative_local (h : AreaMap H μ F s) (a : LocallyLipschitz b) (v : V) :
    LocallyIntegrable (fun x => signed e D F x • relativeD H F b x v) (μ.restrict s) := by
  apply ((field_integrable H μ h.lip a v).mono_measure Measure.restrict_le_self).congr
  filter_upwards [ae_restrict_of_ae h.regular,ae_restrict_mem h.measurable] with x q m
  exact (signed_relative H b v (q m)).symm

theorem twist_measurable (H : Stratified e D i c) (μ : Measure G) [IsHaarMeasure μ]
    (l : LocallyLipschitz F) (a : LocallyLipschitz m) (T : ℂ →L[ℝ] V) :
    AEStronglyMeasurable (twist H F T m) μ :=
  (relative_measurable H μ l a _).sub
    ((aestronglyMeasurable_const (b := I)).smul (relative_measurable H μ l a (T 1)))

theorem AreaMap.twist_local (h : AreaMap H μ F s) (a : LocallyLipschitz m) (T : ℂ →L[ℝ] V) :
    LocallyIntegrable (fun x => signed e D F x • twist H F T m x) (μ.restrict s) := by
  simp only [twist,smul_sub,smul_comm (signed e D F _) I]
  exact (h.relative_local a _).sub ((h.relative_local a _).continuous_smul continuous_const)

end QINilpotent.PaperII.Short
