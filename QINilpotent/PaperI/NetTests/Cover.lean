module

public import QINilpotent.PaperI.NetTests.Probe

/-! Polynomial coverings for the three kinds of tests with arbitrary constraints on the two words. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {Ω A T Y : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T] {a : ExpChart A T}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ} (P : CentralFiltration a n)
    {p : Ω → A → Y} [FiniteDimensional ℝ Y]
    {G L V : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {u : G →* A} (hu : Continuous u) (π : Y →ₗ[ℝ] V)
variable [IsTopologicalGroup G] [IsIsometricSMul G G] [FiniteDimensional ℝ V]
    {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ} (H : Stratified e D i c)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {W : List V → List V → Prop} (ℓ ℓ' : Y × L →ₗ[ℝ] E)

include hu P in
theorem UniformFirst.test_nets (h : UniformFirst a p) :
    Nets WordTest.r (testValue H p u π ℓ ℓ' (W := W)) (WordTest.domain a) := by
  intro k
  let Z := Fin k → V
  let β := LinearMap.fst ℝ T (Z × Z)
  let w := (LinearMap.fst ℝ Z Z).comp (LinearMap.snd ℝ T (Z × Z))
  let v := (LinearMap.snd ℝ Z Z).comp (LinearMap.snd ℝ T (Z × Z))
  have hl := (controlled_linear ℓ).comp (h.probe_control P hu π H β w)
  have hr := (controlled_linear ℓ').comp (h.probe_control P hu π H β v)
  apply (hl.sub hr).net (WordTest.code a k) (by omega : 0 < k+4)
    (WordTest.code_size a k) (b := 4)
  · exact Eventually.of_forall fun _ _ hz => ⟨hz.1,hz.2.1⟩
  · filter_upwards with R z hz ω
    change ℓ (probe H p u π (a.exp (a.exp.symm z.b)) (List.ofFn (pad k z.w)) ω) -
      ℓ' (probe H p u π (a.exp (a.exp.symm z.b)) (List.ofFn (pad k z.v)) ω) = _
    rw [a.exp.apply_symm_apply,probe_pad π H z.b z.w ω hz.2.2.2.1,
      probe_pad π H z.b z.v ω hz.2.2.2.2]
    rfl

end QINilpotent.PaperI.Geometry
