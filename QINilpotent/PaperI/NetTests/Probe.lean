module

public import QINilpotent.PaperI.NetTests.Parameters

/-! A probe reads the ordinary displacement at the endpoint and the logarithm of the lifted path. -/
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

noncomputable def probe (p : Ω → A → Y) (u : G →* A) (π : Y →ₗ[ℝ] V)
    (b : A) (w : List V) (ω : Ω) : Y × L :=
  (moved p u ω b (wordPoint H w),
    e.exp.symm (travel H (movedFirst p u π ω b) w))

noncomputable def testValue (p : Ω → A → Y) (u : G →* A) (π : Y →ₗ[ℝ] V)
    (ℓ ℓ' : Y × L →ₗ[ℝ] E) (z : WordTest A W) (ω : Ω) :=
  ℓ (probe H p u π z.b z.w ω) - ℓ' (probe H p u π z.b z.v ω)

include P hu in
theorem UniformFirst.probe_control (h : UniformFirst a p)
    {k : ℕ} (β : E →ₗ[ℝ] T) (w : E →ₗ[ℝ] (Fin k → V)) :
    Controlled (fun ω x => probe H p u π (a.exp (β x)) (List.ofFn (w x)) ω) :=
  (h.point_control P hu H β w).pair (h.travel_control P hu π H β w)

omit [TopologicalSpace A] [IsTopologicalGroup A] [FiniteDimensional ℝ Y] in
theorem probe_pad (b : A) (w : List V) (ω : Ω) {k : ℕ} (hw : w.length ≤ k) :
    probe H p u π b (List.ofFn (pad k w)) ω = probe H p u π b w ω := by
  obtain ⟨hl,hr⟩ := pad_eq H (movedFirst p u π ω b) k w hw
  rw [probe,hl,hr]
  rfl

end QINilpotent.PaperI.Geometry
