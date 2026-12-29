module

public import QINilpotent.PaperII.Roots.Ideals

/-! The derived algebra is perfect. Its orthogonal complement inside
the algebra is exactly the centre. -/
@[expose] public section
namespace QINilpotent.PaperII.Roots
open Module Filter Topology Set Metric Variation Adapted MatrixGroup
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}

def derived (T : Submodule ℝ (V →L[ℝ] V)) : Submodule ℝ (V →L[ℝ] V) :=
  Submodule.span ℝ {Z | ∃ X ∈ T, ∃ Y ∈ T, br X Y = Z}

def centre (T : Submodule ℝ (V →L[ℝ] V)) := perp T (derived T)

omit [FiniteDimensional ℝ V] in
theorem mem_derived (h : X ∈ T) (k : Y ∈ T) : br X Y ∈ derived T :=
  Submodule.subset_span ⟨X,h,Y,k,rfl⟩

omit [FiniteDimensional ℝ V] in
theorem derived_le (h : ∀ X ∈ T, ∀ Y ∈ T, br X Y ∈ U) : derived T ≤ U := by
  apply Submodule.span_le.mpr
  rintro _ ⟨X,x,Y,y,rfl⟩
  exact h X x Y y

omit [FiniteDimensional ℝ V] in
theorem BracketClosed.ideal (t : BracketClosed T) : IdealIn (derived T) T := by
  have le : derived T ≤ T := derived_le (fun _ x _ y => t x y)
  exact ⟨le,fun _ _ x y => mem_derived x (le y)⟩

theorem Stable.derived_stable (s : Stable T) : Stable (derived T) := by
  intro X h
  unfold derived at h
  induction h using Submodule.span_induction with
  | mem Z h =>
    obtain ⟨X,x,Y,y,rfl⟩ := h
    rw [br_adj]
    exact mem_derived (s y) (s x)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add X Y _ _ x y => rw [map_add]; exact Submodule.add_mem _ x y
  | smul r X _ x => rw [adj_smul]; exact Submodule.smul_mem _ r x

theorem mem_centre (t : BracketClosed T) (s : Stable T) :
    X ∈ centre T ↔ X ∈ T ∧ ∀ Y ∈ T, br X Y = 0 := by
  constructor
  · intro h
    refine ⟨h.1,fun Y y => s.separate (t h.1 y) ?_⟩
    intro Z z
    rw [tr_br]
    exact h.2 _ (mem_derived y z)
  · rintro ⟨x,h⟩
    refine ⟨x,?_⟩
    intro B b
    unfold derived at b
    induction b using Submodule.span_induction with
    | mem B b =>
      obtain ⟨Y,y,Z,_,rfl⟩ := b
      rw [← tr_br,h Y y,zero_mul,map_zero]
    | zero => rw [mul_zero,map_zero]
    | add Y Z _ _ u v => rw [mul_add,map_add,u,v,add_zero]
    | smul r Y _ u => rw [mul_smul_comm,map_smul,u,smul_zero]

theorem centre_stable (s : Stable T) : Stable (centre T) := s.perp_stable s.derived_stable

theorem centre_sum (t : BracketClosed T) (s : Stable T) : centre T ⊔ derived T = T := by
  rw [sup_comm]
  exact s.derived_stable.sum t.ideal.le

theorem centre_disjoint (s : Stable T) : Disjoint (centre T) (derived T) :=
  (s.derived_stable.disjoint T).symm

theorem centre_parts (t : BracketClosed T) (s : Stable T) (x : X ∈ T) :
    ∃ B ∈ centre T, ∃ C ∈ derived T, B + C = X := by
  apply Submodule.mem_sup.mp
  rwa [centre_sum t s]

theorem perfect (t : BracketClosed T) (s : Stable T) : derived (derived T) = derived T := by
  refine le_antisymm t.ideal.closed.ideal.le (derived_le ?_)
  intro X x Y y
  obtain ⟨A,a,B,b,rfl⟩ := centre_parts t s x
  obtain ⟨C,c,D,d,rfl⟩ := centre_parts t s y
  have h := ((mem_centre t s).mp a).2 _ y
  have k := ((mem_centre t s).mp c).2 _ (t.ideal.le b)
  rw [map_add br,LinearMap.add_apply,h,zero_add,map_add,br_skew B C,k,neg_zero,zero_add]
  exact mem_derived b d

end QINilpotent.PaperII.Roots
