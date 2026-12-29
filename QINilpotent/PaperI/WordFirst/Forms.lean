module

public import QINilpotent.PaperI.WordFirst.Abelian

/-! The original projected logarithm defines a first path with the correct changes of base. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open Cuts PaperII Detection Mark Scaling Filter Topology MeasureTheory PaperII.Weak
open scoped NNReal ENNReal Pointwise

universe u
variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    {D : Dilations G} {K J : ℝ≥0}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ V]
variable {Ω T : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A R M : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    {d : ExpChart R M} {m : ℕ} (Q : CentralFiltration d m)
    {a : ExpChart A T} {n : ℕ} (P : CentralFiltration a n)
    {F : Cocycle μ A d} {S : Action A (Hilbert μ)}
    {θ : T →ₗ[ℝ] Values M (Hilbert μ)}
    {u : G →* A} (hu : Continuous u)
variable {U Y : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup Y] [Module ℝ Y]
    (p₀ : M →ₗ[ℝ] Y) (hz : ∀ x y, p₀ (d.ad x y) = 0)

noncomputable def original (F : Cocycle μ A d) (u : G →* A) (p₀ : M →ₗ[ℝ] Y) (j : Y →ₗ[ℝ] V)
    (ω : Ω) (g : G) := j (p₀ (F.b (u g) ω))

include e Q hz in
omit [IsIsometricSMul G G] [FiniteDimensional ℝ V] [IsProbabilityMeasure μ]
    [IsTopologicalGroup A] [TopologicalSpace A] in
theorem original_path (j : Y →ₗ[ℝ] V) (one : ∀ ω, F.b 1 ω = 0)
    (lip : ∀ ω, LipschitzWith K (original F u p₀ j ω)) :
    FirstPaths K (origins F u) (original F u p₀ j) := by
  let _ := e.exp.symm.secondCountableTopology
  refine FirstPaths.of_rule lip (fun ω => ?_) (fun x => ?_) (fun x y => ?_)
  · simp [original,one]
  · exact ((F.moments _).linear (j.comp p₀)).meas
  · filter_upwards [F.rule (u x) (u y)] with ω he
    simp only [original,map_mul,he,abelian_product Q p₀ hz,map_add,origins]

end QINilpotent.PaperI.Geometry
