module

public import QINilpotent.PaperI.ChoiceTuple.Fields

/-! A pairing of two projected fields, or of one such field with a fixed one, is locally a matrix coefficient sum. -/
@[expose] public section
namespace QINilpotent.PaperI.Choices
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace
open Mark

universe u
variable {G : Type*} [Group G] {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} [CompleteSpace E] {M N : Space S} {x y : E}
variable [TopologicalSpace G] {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {Y : L} {hS : S.Strong}
variable [IsTopologicalGroup G]
variable {W : Type*} [AddCommGroup W] [Module ℝ W]
variable {U : Type*} [AddCommGroup U] [Module ℝ U] {F D : Space S → W}
variable {p q : Space S → Values U E}
variable [FiniteDimensional ℝ U] (β : U →ₗ[ℝ] U →ₗ[ℝ] W)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem matrix_pair (x y : Values U E) (l : Dual ℝ W) :
    (fun N => l (pair β (cut N x) y)) ∈ forms S := by
  let b := finBasis ℝ U
  have t := (forms S).sum_mem (t := Finset.univ) fun i _ =>
    (forms S).sum_mem (t := Finset.univ) fun j _ =>
      (forms S).smul_mem (l (β (b i) (b j))) (matrix (x (b.coord i)) (y (b.coord j)))
  convert t using 1
  funext M
  simp only [pair_formula,map_sum,map_smul,cut_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,b,
    mul_comm]

namespace Projected

theorem pair_fixed (hp : Projected e p) (x : Values U E) :
    Readable e (fun M => pair β (p M) x) := by
  intro l M hm
  exact ⟨_,matrix_pair β (p M) x l,fun N le => by simp only [hp M hm N le]⟩

theorem pair_both (hp : Projected e p) (hq : Projected e q) :
    Readable e (fun M => pair β (p M) (q M)) := by
  intro l M hm
  refine ⟨_,matrix_pair β (p M) (q M) l,fun N le => ?_⟩
  simp only [hp M hm N le,hq M hm N le,cut_transfer,cut_cut]

theorem correction [FiniteDimensional ℝ L] (hp : Projected e p) (α : L →ₗ[ℝ] Values U E) :
    Readable e (fun M => K β M (p M) α) :=
  Readable.linear (fun a =>
    Readable.smul _ (hp.pair_both β (Projected.fixed e (α a))))

end Projected

end QINilpotent.PaperI.Choices
