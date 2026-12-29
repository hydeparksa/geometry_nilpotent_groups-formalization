module

public import QINilpotent.PaperI.HessianVelocity.Polynomial

/-! The first comparison equation holds as a limit in every finite moment. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D) (A : M →ₗ[ℝ] M)
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [FiniteDimensional ℝ M] in
theorem rate_line (Y : M) :
    Rate μ (fun t _ => t • Y) (fun _ => 0) (fun _ => Y) := by
  refine ⟨by simp, .const _,?_⟩
  apply (Approaches.fixed (HasMoments.const Y)).congr _ (ae_eq_refl _)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ne : t ≠ 0 := ht
  exact Eventually.of_forall fun _ => by rw [sub_zero, inv_smul_smul₀ ne]

include Q in
theorem step_rate {K s Z : Ω → M} {z : ℝ → Ω → M} (hK : HasMoments μ K)
    (hs : HasMoments μ s) (Y : M) (hz : Rate μ z (fun _ => 0) Z) :
    Rate μ (fun t ω => step d (K ω) (s ω) (t • Y) (z t ω) (A (z t ω - t • Y)))
      K (fun ω => tangent d (K ω) (s ω) Y (Z ω) (A (Z ω - Y))) := by
  have r := (Rate.fixed (hK.pair hs)).pair ((rate_line Y).pair hz)
  have st := r.chain (step_poly Q A) (u := fun ω =>
    tangent d (K ω) (s ω) Y (Z ω) (A (Z ω - Y)))
    (Eventually.of_forall fun ω => step_map_deriv (D := D) A (K ω) (s ω) Y (Z ω))
  simpa only [stepMap,sub_zero,map_zero,step_zero] using! st

end QINilpotent.PaperI.Powers
