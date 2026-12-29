module

public import QINilpotent.PaperI.MarkRows.Stationary

/-! A measurable representative of a field and uniqueness up to null sets. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

variable {Ω U V W : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
variable [FiniteDimensional ℝ U]

noncomputable def rep (p : Values U (Hilbert μ)) (ω : Ω) :=
  ∑ i, p ((finBasis ℝ U).coord i) ω • finBasis ℝ U i

theorem rep_real (p : Values U (Hilbert μ)) : Realises p (rep p) := by
  intro f
  let b := finBasis ℝ U
  have he : p f = ∑ i, f (b i) • p (b.coord i) := by
    simpa only [map_sum,map_smul] using (congrArg p (b.sum_dual_apply_smul_coord f)).symm
  have hs : ∀ᵐ ω ∂μ, ∀ i, (f (b i) • p (b.coord i)) ω = f (b i) * p (b.coord i) ω :=
    ae_all_iff.mpr fun i => Lp.coeFn_smul _ _
  rw [he]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => f (b i) • p (b.coord i)),hs] with ω ho h
  rw [ho,Finset.sum_apply]
  change ∑ i, (f (b i) • p (b.coord i)) ω = f (∑ i, p (b.coord i) ω • b i)
  simp only [h,map_sum,map_smul,smul_eq_mul,mul_comm]

theorem Realises.unique {p : Values U (Hilbert μ)} {x y : Ω → U}
    (h : Realises p x) (k : Realises p y) : x =ᵐ[μ] y := by
  let b := finBasis ℝ U
  have hh : ∀ᵐ ω ∂μ, ∀ i, b.coord i (x ω) = b.coord i (y ω) :=
    ae_all_iff.mpr fun i => ((h _).symm.trans (k _))
  filter_upwards [hh] with ω hω
  apply b.repr.injective
  exact Finsupp.ext (hω)

theorem rep_push [FiniteDimensional ℝ V] (f : U →ₗ[ℝ] V) (p : Values U (Hilbert μ)) :
    rep (push f p) =ᵐ[μ] fun ω => f (rep p ω) :=
  (rep_real _).unique ((rep_real _).push f)

end QINilpotent.PaperI.Mark
