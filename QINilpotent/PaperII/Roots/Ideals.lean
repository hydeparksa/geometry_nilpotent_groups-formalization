module

public import QINilpotent.PaperII.Roots.Dual

/-! Orthogonal ideals for the trace pairing. We need the splitting twice,
first for the derived algebra and then for a kernel on homology. -/
@[expose] public section
namespace QINilpotent.PaperII.Roots
open Module Filter Topology Set Metric Variation Adapted MatrixGroup
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}

def BracketClosed (T : Submodule ℝ (V →L[ℝ] V)) : Prop :=
  ∀ ⦃X Y⦄, X ∈ T → Y ∈ T → br X Y ∈ T

theorem closed_alg (hg : ClosedGroup G) : BracketClosed (alg G) := fun _ _ => hg.bracket

structure IdealIn (U T : Submodule ℝ (V →L[ℝ] V)) : Prop where
  le : U ≤ T
  invariant : ∀ ⦃X Y⦄, X ∈ T → Y ∈ U → br X Y ∈ U

omit [FiniteDimensional ℝ V] in
theorem IdealIn.closed (h : IdealIn U T) : BracketClosed U :=
  fun _ _ a b => h.invariant (h.le a) b

omit [FiniteDimensional ℝ V] in
theorem IdealIn.reverse (h : IdealIn U T) (x : X ∈ U) (y : Y ∈ T) : br X Y ∈ U := by
  rw [br_skew]
  exact U.neg_mem (h.invariant y x)

def perp (T U : Submodule ℝ (V →L[ℝ] V)) : Submodule ℝ (V →L[ℝ] V) where
  carrier := {X | X ∈ T ∧ ∀ Y ∈ U, tr (X*Y) = 0}
  zero_mem' := ⟨T.zero_mem,fun Y _ => by rw [zero_mul,map_zero]⟩
  add_mem' := fun {A B} a b => ⟨T.add_mem a.1 b.1,fun Y y => by
    rw [add_mul,map_add,a.2 Y y,b.2 Y y,add_zero]⟩
  smul_mem' := fun r A a => ⟨T.smul_mem r a.1,fun Y y => by
    rw [smul_mul_assoc,map_smul,a.2 Y y,smul_zero]⟩

omit [FiniteDimensional ℝ V] in
theorem perp_le (T U : Submodule ℝ (V →L[ℝ] V)) : perp T U ≤ T := fun _ x => x.1

theorem Stable.perp_stable (t : Stable T) (u : Stable U) : Stable (perp T U) := by
  intro X h
  refine ⟨t h.1,fun Y y => ?_⟩
  rw [← tr_adj,adj_mul,ContinuousLinearMap.adjoint_adjoint,cyclic]
  exact h.2 _ (u y)

theorem Stable.disjoint (u : Stable U) (T : Submodule ℝ (V →L[ℝ] V)) : Disjoint U (perp T U) :=
  Submodule.disjoint_def.mpr fun _ x y => u.separate x y.2

theorem Stable.sum (u : Stable U) (le : U ≤ T) : U ⊔ perp T U = T := by
  refine le_antisymm (sup_le le (perp_le _ _)) ?_
  intro X h
  obtain ⟨B,hB,e⟩ := u.projection X
  exact Submodule.mem_sup.mpr ⟨B,hB,X-B,⟨T.sub_mem h (le hB),e⟩,add_sub_cancel _ _⟩

omit [FiniteDimensional ℝ V] in
theorem IdealIn.perp_ideal (h : IdealIn U T) (t : BracketClosed T) : IdealIn (perp T U) T := by
  refine ⟨perp_le _ _,?_⟩
  intro X Y x y
  refine ⟨t x y.1,fun Z z => ?_⟩
  rw [br_skew,neg_mul,map_neg,tr_br,y.2 _ (h.invariant x z),neg_zero]

theorem IdealIn.comm (h : IdealIn U T) (u : Stable U) (t : BracketClosed T)
    (x : X ∈ U) (y : Y ∈ perp T U) : br X Y = 0 :=
  Submodule.disjoint_def.mp (u.disjoint T) _ (h.reverse x y.1)
    ((h.perp_ideal t).invariant (h.le x) y)

end QINilpotent.PaperII.Roots
