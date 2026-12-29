module

public import QINilpotent.PaperI.LoopRows.Fields

/-! Only finitely many fields must obey the shift law at a time. No pointwise realisation of the action is needed. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers

variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ} [Fintype ι]
variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {X Y : L} {S : Action G (Hilbert μ)}
    {R : Potential S T} {A B : Coefficients Ω U}
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
variable (b : Coordinates T ι) (h : Equations R e X A)

omit [MetricSpace G] [IsProbabilityMeasure μ] in
theorem shifted_ae (P : Spatial S) {f : Hilbert μ} {z : Ω → ℝ}
    (c : ⇑f =ᵐ[μ] z) (g : G) : ⇑(S.T g f) =ᵐ[μ] fun ω => z (P.shift g ω) :=
  (P.apply g _).trans ((P.mp g).quasiMeasurePreserving.ae_eq_comp c)

omit [MetricSpace G] [IsProbabilityMeasure μ] in
theorem shift_mul (P : Spatial S) {z : Ω → ℝ} (m : HasMoments μ z) (g y : G) :
    (fun ω => z (P.shift (g*y) ω)) =ᵐ[μ] fun ω => z (P.shift y (P.shift g ω)) := by
  have he := (shifted_ae P (asField_ae m) (g*y)).symm
  rw [S.mul] at he
  exact he.trans (shifted_ae P (shifted_ae P (asField_ae m) y) g)

omit [IsProbabilityMeasure μ] in
include h in
theorem velocity_mul (g y : G) :
    (fun ω => A.v (R.P.shift (g*y) ω)) =ᵐ[μ] fun ω => A.v (R.P.shift y (R.P.shift g ω)) := by
  let c := finBasis ℝ U
  filter_upwards [ae_all_iff.mpr fun i => shift_mul R.P (h.velocity (c.coord i)).all g y]
    with ω he
  exact c.repr.injective (Finsupp.ext he)

end QINilpotent.PaperI.Loops
