module

public import QINilpotent.PaperI.CubicRelation.Inner

/-! A homomorphism sends the free cubic stratum into the third intrinsic term. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    {D : Dilations G} {K J : ℝ≥0}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ V]
variable {A T : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    {a : ExpChart A T} {n : ℕ} (P : CentralFiltration a n)
    {u : G →* A} (hu : Continuous u)

include H hu

omit [IsIsometricSMul G G] [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ T] in
theorem maps_to_term (j : ℕ) :
    stratum e i j ≤ (series P j).comap (e.logHom a u hu).toLinearMap := by
  induction j with
  | zero => exact fun _ _ => Submodule.mem_top
  | succ j ih =>
    rw [stratum]
    apply Submodule.span_le.mpr
    rintro _ ⟨v,y,hy,rfl⟩
    change e.logHom a u hu (e.ad (i v) y) ∈ series P (j+1)
    rw [ExpChart.logHom_ad H.smooth P.smooth]
    exact (intrinsic P).lower _ (ih hy)

end QINilpotent.PaperI.Geometry
