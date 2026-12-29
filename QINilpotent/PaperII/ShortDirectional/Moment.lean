module

public import QINilpotent.PaperII.ShortDirectional.Powers
public import QINilpotent.PaperII.ShortDilation.Constant
public import QINilpotent.PaperII.ShortWeights.Parts

/-! Tested signed moments, linear in the chosen reading. A moment may equally be paired on the target using the signed fibre sum. -/
@[expose] public section
namespace QINilpotent.PaperII.ShortDirectional
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Weak Complex Stratified Admissible Fibres Area Short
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
    {s : Set G} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g : G → E} {S : Type*} (l : S → (E →L[ℝ] ℝ)) (n : ℕ)
    (h : AreaMap H μ F s) (a : LocallyLipschitz g)

include h a in
theorem integrable_weight (r : readings l n) :
    LocallyIntegrable (fun x => signed e D F x • r.val (g x)) (μ.restrict s) :=
  ((signed_local H μ h.lip).smul_continuous ((smooth l n r).continuous.comp
    a.continuous)).mono_measure Measure.restrict_le_self

include h a in
theorem paired (r : readings l n) (φ : Kernel e) :
    Integrable (fun x => φ.val (F x) • signed e D F x • r.val (g x)) (μ.restrict s) :=
  h.test_integrable φ (integrable_weight l n h a r)

noncomputable def moment : readings l n →ₗ[ℝ] Functional e univ :=
  LinearMap.mk₂ ℝ
    (fun r φ => ∫ x in s, φ.val (F x) • signed e D F x • r.val (g x) ∂μ)
    (fun r q φ => by
      change (∫ x in s, φ.val (F x) • signed e D F x • (r.val (g x) + q.val (g x)) ∂μ) = _
      simp only [smul_add]
      exact integral_add (paired l n h a r φ) (paired l n h a q φ))
    (fun t r φ => by
      change (∫ x in s, φ.val (F x) • signed e D F x • t • r.val (g x) ∂μ) = _
      simp only [smul_comm (signed e D F _) t,smul_comm (φ.val _) t,integral_smul])
    (fun r φ ψ => by
      change (∫ x in s, (φ.val (F x) + ψ.val (F x)) • signed e D F x • r.val (g x) ∂μ) = _
      simp only [add_smul]
      exact integral_add (paired l n h a r φ) (paired l n h a r ψ))
    (fun t r φ => by
      change (∫ x in s, (t * φ.val (F x)) • signed e D F x • r.val (g x) ∂μ) = _
      simp only [mul_smul,integral_smul])

theorem moment_apply (r : readings l n) (φ : Kernel e) :
    moment l n h a r φ = ∫ y, φ.val y • fibreSum e D F s (r.val ∘ g) y ∂μ :=
  (h.push ((smooth l n r).continuous.comp a.continuous).aestronglyMeasurable
    (integrable_weight l n h a r) (test_compact φ) (test_cont φ)).symm

end QINilpotent.PaperII.ShortDirectional
