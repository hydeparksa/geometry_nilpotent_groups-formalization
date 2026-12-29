module

public import QINilpotent.PaperII.NeutralGroup.NoReverse

/-! A reflection in the long space would give a simultaneous
reversal after multiplication by the generator at its normal.
Thus the first maximisation leaves the identity. -/
@[expose] public section
namespace QINilpotent.PaperII.DoubleWall
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open Edge
open Rotations
open WallLine

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}
variable (d : Pair G D α)
    {R : Module.End ℝ (rootSpace G T (-α))}
    {L : Module.End ℝ (rootSpace G T (-(α+α)))}

theorem Symmetry.reverse {U Z : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z] {s : Rotations.System U Z}
    {R : Module.End ℝ U} {L : Module.End ℝ Z} {w : Z}
    (h : Symmetry s R L) (f : s.long.Reflects L w) (z : Z) :
    s.J w * R * s.J z = -(s.J z * (s.J w * R)) := by
  have e : s.J w * s.J (L z) = -(s.J z * s.J w) := by
    rw [f.2 z,map_sub,map_smul,mul_sub,mul_smul_comm,s.square f.1,
      smul_neg,sub_neg_eq_add,eq_neg_iff_add_eq_zero,add_right_comm,
      s.anti,neg_smul,neg_add_cancel]
  rw [mul_assoc,h.intertwine,← mul_assoc,e,neg_mul,mul_assoc]

theorem Pair.no_reflection (r : 1 < multiplicity G (α+α)) (h : Symmetry d.system R L)
    {w : rootSpace G T (-(α+α))} (f : d.system.long.Reflects L w) : False := by
  apply d.no_reverse (R := d.system.J w * R) _ r
  · intro x y
    rw [mul_apply_eq_comp,mul_apply_eq_comp,d.system.skew w _ _,
      ← mul_apply_eq_comp,d.system.square f.1,LinearMap.neg_apply,one_apply_eq_self,
      map_neg,neg_neg,h.short _ _]
  · intro z
    exact Symmetry.reverse h f z

theorem Pair.cancel_long (r : 1 < multiplicity G (α+α)) (h : Symmetry d.system R L) :
    ∃ A, ∃ a : A ∈ connected G T,
      Symmetry d.system (action d.closed (connected_adj a) α * R) 1 := by
  obtain ⟨A,a,m⟩ := d.adjust_long h.long
  have t := (d.symmetry (connected_adj a)).mul h
  have e : action d.closed (connected_adj a) (α+α) * L = 1 := by
    by_contra n
    obtain ⟨w,f⟩ := m.reflection n
    exact d.no_reflection r t f
  rw [e] at t
  exact ⟨A,a,t⟩

end QINilpotent.PaperII.DoubleWall
