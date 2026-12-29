module

public import QINilpotent.PaperI.ConeContact.Samples

/-! Vanishing of a pure power forces the commutator reading to vanish for every scalar test. This is the analytic input to the least-weight argument. -/
@[expose] public section
namespace QINilpotent.PaperI.Cones
open Module Set
open PaperII PaperII.Weak PaperII.FiniteType Filter Topology NNReal MeasureTheory Measure

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) {B : G → G}
    [MeasurableSpace G] [BorelSpace G] (ρ : Measure G)
    [IsFiniteMeasureOnCompacts ρ] [IsOpenPosMeasure ρ] (b : Centred D B)
    [IsMulRightInvariant ρ] [LocallyCompactSpace G] [IsIsometricSMul G G]

omit [IsOpenPosMeasure ρ] [LocallyCompactSpace G] [IsIsometricSMul G G] in
theorem jet_system (sys : System H B) :
    (jets H ρ b).solves H.tensor (horizontal H.smooth univ H.horizontal.incl) :=
  weak_equations (offset_cont H b) (middle_cont H b) (third_cont H b) ρ H.smooth sys

theorem frozen (sys : System H B) :
    Frozen H.tensor (jets H ρ b) (horizontal H.smooth univ H.horizontal.incl) := by
  intro v h l y
  let E := ℝ ∙ v
  have u : ∀ a ∈ H.horizontal.I E, ∀ x,
      offset H.horizontal B (x*a) - offset H.horizontal B x ∈ H.tensor.common :=
    fun _ m => offset_normal H.triangular b (offset_cont H b) (jets_apply H ρ b)
      (jet_system H ρ b sys) h m
  let L' := (H.tensor.T.flip v).flip y
  suffices sample (jets H ρ b) l ∈ L'.ker from this
  exact (samples_mem H ρ b L'.ker).mpr
    (fun x => frozen_value H b sys u (Submodule.mem_span_singleton_self v) x y) l

include ρ b

theorem first_top {ι : Type*} [Finite ι] (f : Flag.Frame H.tensor ι) (sys : System H B) :
    ∀ x, offset H.horizontal B x ∈ f.layer 1 := by
  apply (samples_mem H ρ b _).mp
  exact samples_top f (jet_system H ρ b sys) (central_horizontal H.smooth H.triangular _ _)
    (frozen H ρ b sys)

theorem upper_normal {ι : Type*} [Finite ι] (f : Flag.Frame H.tensor ι) (sys : System H B)
    {v : V} (hv : v ∈ aboveHalf f) {y : G} (hy : y ∈ H.horizontal.I (ℝ ∙ v)) (x : G) :
    offset H.horizontal B (x*y) - offset H.horizontal B x ∈ H.tensor.common := by
  have w := jet_system H ρ b sys
  exact offset_normal H.triangular b (offset_cont H b) (jets_apply H ρ b) w
    (upper_powers f w (central_horizontal H.smooth H.triangular _ _) (frozen H ρ b sys) hv) hy x

end QINilpotent.PaperI.Cones
