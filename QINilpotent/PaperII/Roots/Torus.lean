module

public import QINilpotent.PaperII.Roots.Derived

/-! Maximal commuting spaces of symmetric operators. Maximality is
expressed as the symmetric centraliser condition. -/
@[expose] public section
namespace QINilpotent.PaperII.Roots
open Module Filter Topology Set Metric Variation Adapted MatrixGroup
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}

def symmetric (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : Submodule ℝ (V →L[ℝ] V) where
  carrier := {X | X† = X}
  zero_mem' := map_zero _
  add_mem' := fun {A B} (a : A† = A) (b : B† = B) => by
    change (A+B)† = A+B
    rw [map_add,a,b]
  smul_mem' := fun r A (a : A† = A) => (adj_smul r A).trans (congrArg (r • ·) a)

structure Commuting (G : Subgroup (V ≃ₗ[ℝ] V)) (T : Submodule ℝ (V →L[ℝ] V)) : Prop where
  le : T ≤ alg G
  sym : ∀ ⦃X⦄, X ∈ T → X† = X
  comm : ∀ ⦃X Y⦄, X ∈ T → Y ∈ T → br X Y = 0

structure Torus (G : Subgroup (V ≃ₗ[ℝ] V)) (T : Submodule ℝ (V →L[ℝ] V)) : Prop
    extends Commuting G T where
  maximal : ∀ ⦃X⦄, X ∈ alg G → X† = X → (∀ Y ∈ T, br X Y = 0) → X ∈ T

theorem Commuting.extend (h : Commuting G T) (x : X ∈ alg G) (s : X† = X)
    (c : ∀ Y ∈ T, br X Y = 0) : Commuting G (T ⊔ ℝ ∙ X) := by
  refine ⟨sup_le h.le (Submodule.span_le.mpr (singleton_subset_iff.mpr x)),?_,?_⟩
  · intro A a
    obtain ⟨B,b,C,m,rfl⟩ := Submodule.mem_sup.mp a
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp m
    rw [map_add,h.sym b,adj_smul,s]
  · intro A B a b
    obtain ⟨C,cC,E,e,rfl⟩ := Submodule.mem_sup.mp a
    obtain ⟨D,cD,F,f,rfl⟩ := Submodule.mem_sup.mp b
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp e
    obtain ⟨q,rfl⟩ := Submodule.mem_span_singleton.mp f
    have d : br C X = 0 := by rw [br_skew,c _ cC,neg_zero]
    have z : br X X = 0 := sub_self _
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,h.comm cC cD,d,
      c _ cD,z,smul_zero,add_zero]

theorem torus_exists (G : Subgroup (V ≃ₗ[ℝ] V)) : ∃ T, Torus G T := by
  have b : Commuting G ⊥ := by
    refine ⟨bot_le,?_,?_⟩
    · intro X h
      rw [Submodule.mem_bot] at h
      rw [h,map_zero]
    · intro X Y _ h
      rw [Submodule.mem_bot] at h
      rw [h,map_zero]
  obtain ⟨T,t⟩ := exists_maximal_of_wellFoundedGT (Commuting G) ⟨⊥,b⟩
  refine ⟨T,t.prop,?_⟩
  intro X x s c
  exact t.le_of_ge (t.prop.extend x s c) le_sup_left
    (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))

theorem Torus.trace (t : Torus G T) (f : T →ₗ[ℝ] ℝ) (H : T) :
    tr ((sharp T f).val * H.val) = f H := by
  simpa only [frob_eq,t.sym (sharp T f).property] using sharp_eq f H

theorem Torus.central (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G) :
    centre (alg G) ⊓ symmetric V ≤ T := by
  intro X x
  obtain ⟨a,b⟩ := (mem_centre (closed_alg hg) (stable_alg hg p)).mp x.1
  exact t.maximal a x.2 (fun Y hY => b Y (t.le hY))

theorem Torus.split (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G) :
    (centre (alg G) ⊓ symmetric V) ⊔ (T ⊓ derived (alg G)) = T := by
  refine le_antisymm (sup_le (t.central hg p) inf_le_left) ?_
  intro X x
  have s := stable_alg hg p
  obtain ⟨A,a,B,b,rfl⟩ := centre_parts (closed_alg hg) s (t.le x)
  have eq := t.sym x
  rw [map_add] at eq
  have e : A† - A = B - B† := by
    rw [sub_eq_sub_iff_add_eq_add]
    exact eq.trans (add_comm _ _)
  have da := (centre (alg G)).sub_mem (centre_stable s a) a
  have db := (derived (alg G)).sub_mem b (s.derived_stable b)
  rw [← e] at db
  have m : A ∈ centre (alg G) ⊓ symmetric V :=
    ⟨a,sub_eq_zero.mp (Submodule.disjoint_def.mp (centre_disjoint s) _ da db)⟩
  have y := T.sub_mem x (t.central hg p m)
  rw [add_sub_cancel_left] at y
  exact Submodule.mem_sup.mpr ⟨A,m,B,⟨y,b⟩,rfl⟩

theorem split_disjoint (T : Submodule ℝ (V →L[ℝ] V)) (hg : ClosedGroup G) (p : PolarGroup G) :
    Disjoint (centre (alg G) ⊓ symmetric V) (T ⊓ derived (alg G)) :=
  (centre_disjoint (stable_alg hg p)).mono inf_le_left inf_le_right

end QINilpotent.PaperII.Roots
