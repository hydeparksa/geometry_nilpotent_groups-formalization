module

public import QINilpotent.PaperII.Relation.Coordinates
public import QINilpotent.PaperII.Relation.Support

/-! Every non-zero real bivector has a non-zero contraction.
In a basis, twice a two-form is the sum of coordinate covectors
wedged with the corresponding insertions. -/
@[expose] public section
namespace QINilpotent.PaperII.Relation
open Module Filter Topology Set Metric Weak Forms MeasureTheory NNReal
open MeasureTheory.Measure (IsHaarMeasure)
open scoped ContDiff

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ξ η ζ : V →L[ℝ] ℝ} {C : Form V 2 →L[ℝ] ℂ}

noncomputable def slot (α : Form V 2) (v : V) : V →L[ℝ] ℝ :=
  (ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1)).symm (α.curryLeft v)

theorem slot_apply (α : Form V 2) (v w : V) : slot α v w = α ![v,w] := by
  have eq : cov (slot α v) = α.curryLeft v :=
    (ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1)).apply_symm_apply _
  exact DFunLike.congr_fun eq ![w]

theorem swap (α : Form V 2) (v w : V) : α ![w,v] = -α ![v,w] := by
  have eq : ![w,v] = ![v,w] ∘ Equiv.swap (0 : Fin 2) 1 := by
    funext j
    fin_cases j <;> simp
  rw [eq]
  exact α.toAlternatingMap.map_swap _ (by decide)

variable [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι] (u : Basis ι ℝ V)

theorem expand_left (α : Form V 2) (v w : V) :
    ∑ j, coord u j v * slot α (u j) w = α ![v,w] := by
  let f := (simple ![w]).comp α.curryLeft
  simp only [slot_apply]
  change ∑ j, coord u j v * f (u j) = f v
  conv_rhs => rw [← u.sum_repr v,map_sum]
  exact Finset.sum_congr rfl fun j _ => (map_smul f _ _).symm

theorem twice (α : Form V 2) :
    ∑ j, area (coord u j) (slot α (u j)) = (2:ℝ) • α := by
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [sum_apply,area_apply,Finset.sum_sub_distrib,expand_left,smul_apply]
  rw [swap α (v 0) (v 1),show ![v 0,v 1] = v by funext j; fin_cases j <;> rfl,smul_eq_mul]
  ring

theorem exists_contraction {z : Chain V 2} (n : z ≠ 0) :
    ∃ ξ : V →L[ℝ] ℝ, contract z (cov ξ) ≠ 0 := by
  by_contra! h
  apply n
  apply ContinuousLinearMap.ext
  intro α
  have k (ξ η : V →L[ℝ] ℝ) : z (area ξ η) = 0 := by
    rw [area,← contract_eq,h,map_zero]
  have t := congrArg z (twice (finBasis ℝ V) α)
  simp only [map_sum,k,Finset.sum_const_zero,map_smul,smul_eq_mul] at t
  change z α = 0
  linarith

end QINilpotent.PaperII.Relation
