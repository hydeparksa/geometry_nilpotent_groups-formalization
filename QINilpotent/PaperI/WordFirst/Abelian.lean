module

public import QINilpotent.PaperI.WordFirst.Power

/-! In the ordinary first coordinate the only change consists of two stationary endpoints. -/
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

include Q hz

omit [IsProbabilityMeasure μ] in
theorem abelian_product (x y : M) : p₀ (d.product (x,y)) = p₀ x + p₀ y := by
  have h := Q.product_mod (N := ⊤) (M := LinearMap.ker p₀)
    (fun _ _ _ _ => Submodule.mem_top) (fun _ _ _ _ => hz _ _)
    (Submodule.mem_top (x := x)) (Submodule.mem_top (x := y))
  rwa [LinearMap.mem_ker,map_sub,map_add,sub_eq_zero] at h

omit [IsIsometricSMul G G] [FiniteDimensional ℝ V] [IsTopologicalGroup A] [IsProbabilityMeasure μ] [TopologicalSpace A] in
theorem gauge_endpoints {z : Ω → M} (h : PolyMoments μ z) (u : G →* A) (F : Cocycle μ A d) :
    Growth μ wordCost 0 (fun w ω =>
      p₀ (wordLog H F u w ω) - p₀ (F.adjust z (u (wordPoint H w)) ω)) := by
  have t := (stationary_bound h (wordCost (V := V))).linear p₀
  apply (t.sub (t.shift (σ := fun w => F.shift (u (wordPoint H w))) (fun _ => F.mp _))).congr
  intro w
  filter_upwards with ω
  simp only [wordLog,atWord,Cocycle.adjust,changeLog,abelian_product Q p₀ hz,map_neg]
  abel

end QINilpotent.PaperI.Geometry
