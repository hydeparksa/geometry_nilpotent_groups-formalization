module

public import QINilpotent.PaperI.ClassPairs.Theorem

/-! The scalar formulation of pr:pair is equivalent to allowing arbitrary second sections, with fixed first lifts. -/
@[expose] public section
namespace QINilpotent.PaperI.Discrepancy
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure
open LieSubmodule

variable {H U : Type*} [LieRing H] [LieAlgebra ℝ H] [AddCommGroup U] [Module ℝ U]
    {N : LieIdeal ℝ H} (V : Piece N (second N) U) (E : Submodule ℝ U)
variable {W : Type*} [AddCommGroup W] [Module ℝ W] (T : Piece (second N) (third N) W)

theorem choose_second (p : Dual ℝ H) {z : H} (hz : z ∈ third N) (nonzero : p z ≠ 0) :
    ∃ T' : Piece (second N) (third N) W, T'.p = T.p ∧ ∀ w, p (T'.s w) = 0 := by
  let u := (p z)⁻¹ • z
  have hu : u ∈ third N := (third N).smul_mem (p z)⁻¹ hz
  have unit : p u = 1 := by unfold u; rw [map_smul,smul_eq_mul,inv_mul_cancel₀ nonzero]
  let t := T.s - (p.comp T.s).smulRight u
  have ht (w : W) : t w = T.s w - p (T.s w) • u := rfl
  refine ⟨{ T with s := t, mem := ?_, inv := ?_ },rfl,?_⟩
  · intro w
    rw [ht]
    exact (second N).sub_mem (T.mem w) (third_le N ((third N).smul_mem _ hu))
  · intro w
    rw [ht,map_sub,map_smul,T.kill _ hu,smul_zero,sub_zero,T.inv]
  · intro w
    change p (t w) = 0
    rw [ht,map_sub,map_smul,unit,smul_eq_mul,mul_one,sub_self]

def SectionTest (W : Type*) [AddCommGroup W] [Module ℝ W] : Prop :=
  ∀ (T : Piece (second N) (third N) W) (p : Dual ℝ H),
    (∀ a : H, ∀ b ∈ third N, p ⁅a,b⁆ = 0) →
    (∀ x ∈ E, ∀ y ∈ E, p (⁅V.s x,V.s y⁆ - T.s (beta V T x y)) = 0) →
    ∀ z ∈ third N, p z = 0

include T in
theorem paired_iff : Paired V E ↔ SectionTest V E W := by
  constructor
  · intro h A p inv vanish z hz
    let f := p.comp (LinearMap.id - A.s.comp A.p)
    have ef (u : H) (hu : u ∈ third N) : f u = p u := by
      change p (u - A.s (A.p u)) = p u
      rw [A.kill _ hu,map_zero,sub_zero]
    rw [← ef z hz]
    exact h f (fun a b hb => (ef _ ((third N).lie_mem hb)).trans (inv a b hb)) vanish z hz
  · intro h p inv vanish z hz
    by_contra ne
    obtain ⟨A,_,ha⟩ := choose_second T p hz ne
    refine ne (h A p inv ?_ z hz)
    intro x hx y hy
    rw [map_sub,ha,vanish x hx y hy,sub_zero]

end QINilpotent.PaperI.Discrepancy
