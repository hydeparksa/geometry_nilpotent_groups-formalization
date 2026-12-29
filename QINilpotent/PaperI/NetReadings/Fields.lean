module

public import QINilpotent.PaperI.NetReadings.Output

/-! The second reading carries both the ordinary component and the action, with its operator norm. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
variable {Y B Z : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (j : V →ₗ[ℝ] Y) (π : Y →ₗ[ℝ] V)
    (q₂ : L →ₗ[ℝ] B) (q₃ : L →ₗ[ℝ] Z)

noncomputable def offRead (L : Type*) [NormedAddCommGroup L] [NormedSpace ℝ L] :
    Y × L →ₗ[ℝ] Y := (LinearMap.id - j.comp π).comp (LinearMap.fst ℝ Y L)

noncomputable def firstRead (L : Type*) [NormedAddCommGroup L] [NormedSpace ℝ L] :
    Y × L →ₗ[ℝ] V := π.comp (LinearMap.fst ℝ Y L)

noncomputable def normedPair (V B Z : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] :
    B × (V →ₗ[ℝ] Z) →ₗ[ℝ] B × (V →L[ℝ] Z) :=
  LinearMap.prodMap LinearMap.id LinearMap.toContinuousLinearMap.toLinearMap

noncomputable def secondRead (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    Y × L →ₗ[ℝ] B × (V →L[ℝ] Z) :=
  (normedPair V B Z).comp (((q₂.comp (H.layer 1)).prod
    (actionReader H q₃)).comp (LinearMap.snd ℝ Y L))

noncomputable def topRead (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    Y × L →ₗ[ℝ] Z := (q₃.comp (H.layer 2)).comp (LinearMap.snd ℝ Y L)

structure PathTests (z : List V → Y × L) (k : ℕ) (ρ r δ : ℝ) : Prop where
  off : ∀ w, Fits k ρ w → ‖offRead j π L (z w)‖ ≤ r^(1-δ)
  first : Checks H (relators e i q₃) (fun w => firstRead π L (z w)) k ρ (r^(1-δ))
  second : Checks H (relators e i q₃) (fun w => secondRead H q₂ q₃ Y (z w)) k ρ (r^(2-δ))
  top : Checks H (relators e i q₃) (fun w => topRead H q₃ Y (z w)) k ρ (r^(3-δ))

end QINilpotent.PaperI.Geometry
