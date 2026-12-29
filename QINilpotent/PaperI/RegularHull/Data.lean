module

public import QINilpotent.PaperI.MeasurableAction.Shift
public import QINilpotent.PaperI.HullEndpoint.Metric
public import QINilpotent.Common.RelativeVelocity

/-! The hypotheses on a regular ergodic hull. Of the uniform derivative bounds only the first is used. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Filter Topology MeasureTheory Metric
open Cuts Mark Scaling Geometry
open scoped Pointwise ENNReal RealInnerProductSpace

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {G H M : Type*} [Group G] [MetricSpace G]
    [Group H] [MetricSpace H] [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M}

structure RegularHull (μ : Measure Ω) [IsProbabilityMeasure μ] (e : ExpChart G L)
    (d : ExpChart H M) where
  shift : Shift μ G
  map : Ω → G → H
  joint : let _ := borel G
          let _ := borel H
          Measurable (fun z : G × Ω => map z.2 z.1)
  based : ∀ ω, map ω 1 = 1
  cocycle : ∀ ω g k, map ω (g*k) = map ω g * map (shift.act g ω) k
  metric : ∃ K R, ∀ ω, QuasiIsometry K R (map ω)
  jet : Ω → L →L[ℝ] M
  at_zero : ∀ ω a, HasDerivAt (fun t : ℝ => d.exp.symm (map ω (e.exp (t • a)))) (jet ω a) 0
  bounded : ∃ A : ℝ, 0 ≤ A ∧ ∀ ω, ‖jet ω‖ ≤ A

namespace RegularHull
variable (T : RegularHull μ e d)

noncomputable def log (x : G) (ω : Ω) : M := d.exp.symm (T.map ω x)

theorem log_zero (ω : Ω) : T.log 1 ω = 0 := by
  rw [log,T.based,← d.zero,d.exp.symm_apply_apply]

theorem log_rule (g k : G) (ω : Ω) :
    T.log (g*k) ω = d.product (T.log g ω,T.log k (T.shift.act g ω)) := by
  simp only [log,T.cocycle,ExpChart.product,d.exp.apply_symm_apply]

theorem log_joint :
    let _ := borel G
    let _ := borel M
    Measurable (Function.uncurry T.log) := by
  let _ := borel G
  let _ := borel H
  let _ := borel M
  have : BorelSpace H := ⟨rfl⟩
  have : BorelSpace M := ⟨rfl⟩
  exact d.exp.symm.continuous.measurable.comp T.joint

theorem log_ae [FiniteDimensional ℝ M] (g : G) : AEStronglyMeasurable (T.log g) μ := by
  let _ := borel G
  let _ := borel M
  have : BorelSpace M := ⟨rfl⟩
  exact (Measurable.of_uncurry_left T.log_joint).aestronglyMeasurable

end RegularHull

end QINilpotent.PaperI.Hull
