module

public import QINilpotent.PaperII.ShortWeights.Parts

/-! The derivative term is a priori only a signed integrable density. Its polynomiality, at any fixed order, gives polynomiality of the original moment at the order prescribed by growth. -/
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

namespace AreaMap
variable (h : AreaMap H μ F s)
include h

theorem weak_twist (w : Law H μ F s) (a : LocallyLipschitz m) (T : ℂ →L[ℝ] V) :
    WeakTwisted μ e i T (fibreSum e D F s m) (fibreSum e D F s (twist H F T m)) := by
  intro φ
  rw [← h.parts w φ a (T I),← h.parts w φ a (T 1),h.push (twist_measurable H μ h.lip a T)
    (h.twist_local a T) (test_compact φ) (test_cont φ),← integral_smul]
  rw [← integral_sub (g := fun x => I • φ.val (F x) • signed e D F x •
      relativeD H F m x (T 1)) (h.test_integrable φ (h.relative_local a (T I)))
    ((h.test_integrable φ (h.relative_local a (T 1))).smul I)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [twist,smul_sub,smul_comm (signed e D F _) I,smul_comm (φ.val _) I]

theorem differentiated (w : Law H μ F s) (p : Graph.Flat e i T)
    (l : LipschitzWith K F) (a : LocallyLipschitz m) (t : Cost n m)
    (b : PlanePoly μ e i T k (fibreSum e D F s (twist H F T m))) :
    PlanePoly μ e i T (H.dimension+n+1) (fibreSum e D F s m) := by
  have v := h.local_weight a.continuous.aestronglyMeasurable
    (((signed_local H μ h.lip).smul_continuous a.continuous).mono_measure Measure.restrict_le_self)
  have f := h.local_weight (twist_measurable H μ h.lip a T) (h.twist_local a T)
  exact (h.weak_twist w a T).polynomial H p v f
    ((h.moment_growth l a.continuous t).pair H p v) b

end AreaMap

end QINilpotent.PaperII.Short
