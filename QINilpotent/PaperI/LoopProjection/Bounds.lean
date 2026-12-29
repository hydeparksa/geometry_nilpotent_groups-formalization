module

public import QINilpotent.PaperI.LoopProjection.Rows

/-! On a list with two letters the relative displacement controls both the raw and the measured first layer. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {Ω G L U : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {w : Bool → L} {P : G →* G} (π : Projection e w P)
    [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ} {S : Action G (Hilbert μ)}
    {A : Coefficients Ω U} {R : Potential S T}
variable {σ : DyadicLaw G} {d : ℝ} {ι : Type*} [Fintype ι] (f : Flag.Frame T ι)

noncomputable def fee (d : ℝ) (i : ι) := d * (f.w i:ℝ)

structure Comparison (σ : DyadicLaw G) (d : ℝ) (R : Potential S T) : Prop where
  full : Boxes μ σ 1 R.f
  projected : Boxes μ σ 1 (π.project R).f
  difference : Boxes μ σ d (fun g ω => R.f g ω - (π.project R).f g ω)
  measured : Measured σ R (Coordinates.frame f) (fee f d)
  restricted : Measured σ (π.project R) (Coordinates.frame f) (fee f d)

theorem comparison [IsProbabilityMeasure μ] (hd : d ∈ Icc (0:ℝ) 1)
    (raw : ∀ l, BoxCost 1 (sample σ ((π.project R).row l)))
    (diff : ∀ l, BoxCost d (sample σ (fun g => R.row l g - (π.project R).row l g)))
    (marks : Measured σ (π.project R) (Coordinates.frame f) (fee f d))
    (change : ∀ i, let l := reading f i
                   BoxCost (fee f d i) (sample σ (fun g => R.row l g - (π.project R).row l g))) :
    Comparison π f σ d R := by
  refine ⟨Boxes.of_rows R.first zero_le_one ?_, Boxes.of_rows (π.project R).first zero_le_one raw,
    Boxes.of_rows (R.first.sub (π.project R).first) hd.1 ?_, ?_, marks⟩
  · intro l B hB
    apply (((diff l B hB).raise hd.2).add (raw l B hB)).congr
    intro n x _
    exact sub_add_cancel _ _
  · intro l B hB
    apply (diff l B hB).congr
    intro n x _
    let g := σ.act (n:ℤ) x
    apply Lp.ext
    refine (Lp.coeFn_sub _ _).trans (EventuallyEq.trans ?_
      ((((R.first.sub (π.project R).first).map l).ae g).symm))
    filter_upwards [R.row_ae l g,(π.project R).row_ae l g] with ω a b
    rw [Pi.sub_apply,a,b,map_sub]
  intro i B hB
  apply ((change i B hB).add (marks i B hB)).congr
  intro n x _
  exact sub_add_cancel _ _

end QINilpotent.PaperI.Loops
