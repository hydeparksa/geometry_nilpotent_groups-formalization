module

public import Mathlib.Algebra.Lie.InvariantForm
public import QINilpotent.PaperII.DerivedSplit.Abelian

/-! The trace form on a perfect transpose-stable real matrix Lie algebra is non-degenerate and invariant. Its simple summands are the atoms of the ideal lattice. -/
@[expose] public section
namespace QINilpotent.PaperII.DerivedSplit
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge SimpleRoots
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}
variable (S : LieSubalgebra ℝ (V →L[ℝ] V))

noncomputable def traceForm : LinearMap.BilinForm ℝ S :=
  LinearMap.mk₂ ℝ (fun x y : S => tr (x.val * y.val))
    (fun x y z => by rw [show (x+y).val = x.val+y.val from rfl,add_mul,map_add])
    (fun r x y => by rw [show (r • x).val = r • x.val from rfl,smul_mul_assoc,map_smul])
    (fun x y z => by rw [show (y+z).val = y.val+z.val from rfl,mul_add,map_add])
    (fun r x y => by rw [show (r • y).val = r • y.val from rfl,mul_smul_comm,map_smul])

theorem trace_nondegenerate (s : Stable S.toSubmodule) : (traceForm S).Nondegenerate := by
  constructor
  · intro x h
    exact Subtype.ext (s.separate x.property (fun Y y => h ⟨Y,y⟩))
  · intro x h
    exact Subtype.ext (s.separate x.property (fun Y y => (Roots.cyclic _ _).trans (h ⟨Y,y⟩)))

omit [FiniteDimensional ℝ V] in
theorem trace_invariant : LinearMap.BilinForm.lieInvariant S (traceForm S) := by
  intro x y z
  change tr (br x.val y.val * z.val) = -tr (y.val * br x.val z.val)
  rw [br_skew,neg_mul,map_neg,tr_br]

theorem abelian_ideal (s : Stable S.toSubmodule) (p : derived S.toSubmodule = S.toSubmodule)
    (I : LieIdeal ℝ S) (a : IsLieAbelian I) : I = ⊥ := by
  let U := I.toSubmodule.map S.toSubmodule.subtype
  have c : BracketClosed S.toSubmodule := fun _ _ x y => S.lie_mem x y
  have i : IdealIn U S.toSubmodule := by
    refine ⟨?_,?_⟩
    · rintro _ ⟨y,_,rfl⟩
      exact y.property
    rintro X _ x ⟨y,h,rfl⟩
    exact ⟨⁅(⟨X,x⟩ : S),y⁆,I.lie_mem h,rfl⟩
  have h : U = ⊥ := by
    apply abelian_bot c s p i
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact congrArg (fun z : I => z.val.val) (trivial_lie_zero I I ⟨x,hx⟩ ⟨y,hy⟩)
  apply (LieSubmodule.eq_bot_iff I).mpr
  intro x hx
  have m : x.val ∈ U := ⟨x,hx,rfl⟩
  rw [h,Submodule.mem_bot] at m
  exact Subtype.ext m

theorem semisimple (s : Stable S.toSubmodule) (p : derived S.toSubmodule = S.toSubmodule) :
    LieAlgebra.IsSemisimple ℝ S :=
  LieAlgebra.InvariantForm.isSemisimple_of_nondegenerate (traceForm S) (trace_nondegenerate S s)
    (trace_invariant S) (fun x y h => (Roots.cyclic y.val x.val).trans h)
    (fun I atom a => atom.1 (abelian_ideal S s p I a))

end QINilpotent.PaperII.DerivedSplit
