module

public import QINilpotent.PaperI.HessianSlow.Error

/-! The incoming row in a long square and both terms in a short square enjoy the quotient gain. The mixed order retains just one linear row. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

variable {Ω G L U : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {X Y : L} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {S : Action G (Hilbert μ)} {R : Potential S T} {A B : Coefficients Ω U}
variable {σ : DyadicLaw G} {D E : Submodule ℝ U} {ε : ℝ} {y : U}
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
variable (s : Slow R σ D E ε) (h : Equations R e X A)

noncomputable def lead (T : Triple U ℝ) (y x : U) : Dual ℝ U := (T.T y).flip x

omit [FiniteDimensional ℝ U] in
theorem lead_apply (T : Triple U ℝ) (y x v : U) : lead T y x v = T.T y v x := rfl

namespace Slow
include s

omit [FiniteDimensional ℝ U] [IsProbabilityMeasure μ] in
theorem long_lead (hy : y ∈ D) :
    Boxes μ σ (1-5*ε) (fun x ω => lead T y y (R.f x ω)) :=
  (s.off.map (lead T y y)).congr fun _ =>
    Eventually.of_forall fun _ => (off_middle s.last hy y _).symm

include h in
theorem short_interior (y : U) : Boxes μ σ (1-ε) (R.interior A y) := by
  have p := ((s.second.map (lead T y A.i)).neg)
  have q := s.second.triple h.speed_cost (Boxes.fixed y) T
  rw [add_zero,add_zero] at q
  exact ((p.add q).sub ((Boxes.real R.P (h.lower y)).raise (by linarith [s.small]))).congr
    fun _ => Eventually.of_forall fun _ => by
      simp only [Potential.interior,lead_apply]
      rw [← off_common_left s.common,← off_common_mid s.common]

include h in
theorem long_remainder (hy : y ∈ D) :
    Boxes μ σ (1-5*ε) (fun x ω =>
      R.interior A y x ω + lead T y A.i (R.f x ω) -
        (T.T (A.v (R.P.shift x ω)) (R.f x ω) y + T.T (R.f x ω) (A.v (R.P.shift x ω)) y +
          T.T (R.f x ω) (R.f x ω) 0)) := by
  have q := h.speed_cost.triple s.off (Boxes.fixed y) T
  rw [zero_add,add_zero] at q
  exact (q.neg.sub ((Boxes.real R.P (h.lower y)).raise (by linarith [s.small]))).congr
    fun _ => Eventually.of_forall fun _ => by
      simp only [Potential.interior,lead_apply,map_zero]
      rw [← off_middle s.last hy]
      ring

end Slow

end QINilpotent.PaperI.Powers
