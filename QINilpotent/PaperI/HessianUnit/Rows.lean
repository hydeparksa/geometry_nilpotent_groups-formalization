module

public import QINilpotent.PaperI.HessianList.Theorem
public import QINilpotent.PaperI.ListLetters.Weighted
public import QINilpotent.PaperI.AreaLetter.Derivative

/-! The scalar first components are actual additive increments, with stationary velocities on every marked letter. -/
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

namespace Potential

variable (R : Potential S T)

noncomputable def row (l : Dual ℝ U) := (R.first.map l).field

theorem row_ae (l : Dual ℝ U) (g : G) : ⇑(R.row l g) =ᵐ[μ] fun ω => l (R.f g ω) :=
  (R.first.map l).ae g

theorem regular (l : Dual ℝ U) : Areas.Regular (R.row l) := (R.first.map l).regular

theorem row_add (l : Dual ℝ U) : Scaling.Additive S (R.row l) := by
  intro g h
  apply Lp.ext
  filter_upwards [R.row_ae l (g*h),R.add g h,Lp.coeFn_add (R.row l g) (S.T g (R.row l h)),
    R.row_ae l g,R.P.apply g (R.row l h),
    (R.P.mp g).quasiMeasurePreserving.ae_eq_comp (R.row_ae l h)] with ω a b c r s t
  rw [a,b,map_add,c,Pi.add_apply,r,s,t]
  rfl

end Potential

namespace Equations

variable (h : Equations R e X A)

noncomputable def speed (l : Dual ℝ U) := asField (h.velocity l).all

theorem speed_ae (l : Dual ℝ U) : ⇑(h.speed l) =ᵐ[μ] fun ω => l (A.v ω) :=
  asField_ae _

theorem speed_poly (l : Dual ℝ U) : PolyMoments μ ⇑(h.speed l) :=
  (h.velocity l).congr (h.speed_ae l).symm

theorem row_velocity (l : Dual ℝ U) : Areas.Velocity e S X (R.row l) (h.speed l) := by
  intro g
  apply (h.df l g).origin (fun _ => R.row_ae l _)
  exact (R.P.apply _ _).trans ((R.P.mp g).quasiMeasurePreserving.ae_eq_comp (h.speed_ae l))

end Equations

end QINilpotent.PaperI.Powers
