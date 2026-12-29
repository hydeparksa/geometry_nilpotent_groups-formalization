module

public import QINilpotent.PaperII.FaceImage.Strings

/-! On a Lie algebra generated in degree one, identities of derivations may be checked there. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule

variable {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [LieRing L] [LieAlgebra ℝ L]
    {i : V →ₗ[ℝ] L} {X Y : V →L[ℝ] V} {A B : LieDerivation ℝ L L}

def Lifts (i : V →ₗ[ℝ] L) (X : V →L[ℝ] V) (A : LieDerivation ℝ L L) :=
  ∀ x, A (i x) = i (X x)

namespace Lifts

theorem lie (p : Lifts i X A) (q : Lifts i Y B) : Lifts i (br X Y) ⁅A,B⁆ := by
  intro x
  rw [LieDerivation.lie_apply,q x,p x,p (Y x),q (X x),← map_sub]
  rfl

theorem iter (p : Lifts i X A) (q : Lifts i Y B) (k : ℕ) :
    Lifts i ((br X ^ k) Y) (Serre.iter A k B) := by
  induction k with
  | zero => exact q
  | succ k ih => rw [pow_succ',mul_apply_eq_comp]; exact p.lie ih

theorem power (p : Lifts i X A) (k : ℕ) (x : V) :
    (A.toLinearMap ^ k) (i x) = i ((X ^ k) x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,pow_succ',mul_apply_eq_comp]
    exact p _

theorem unique (g : LieSubalgebra.lieSpan ℝ L (Set.range i) = ⊤)
    (p : Lifts i X A) (q : Lifts i X B) : A = B := by
  apply LieDerivation.ext
  intro z
  have t : z ∈ LieSubalgebra.lieSpan ℝ L (Set.range i) := by rw [g]; trivial
  refine LieSubalgebra.lieSpan_induction ℝ (p := fun v _ => A v = B v)
    ?_ (by simp) ?_ ?_ ?_ t
  · rintro _ ⟨x,rfl⟩
    exact (p x).trans (q x).symm
  · intro x y _ _ u v
    rw [map_add,map_add,u,v]
  · intro a x _ u
    rw [map_smul,map_smul,u]
  intro x y _ _ u v
  rw [A.apply_lie_eq_add,B.apply_lie_eq_add,u,v]

theorem zero : Lifts i 0 0 := by intro x; simp

theorem smul (p : Lifts i X A) (r : ℝ) : Lifts i (r • X) (r • A) := by
  intro x
  change r • A (i x) = i (r • X x)
  rw [p x,map_smul]

end Lifts

end QINilpotent.PaperII.Higher
