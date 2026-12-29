module

public import QINilpotent.PaperII.Roots.Norm

/-! A regular direction has the same centraliser as the entire torus.
Generic choices can separate additional weights from homology. -/
@[expose] public section
namespace QINilpotent.PaperII.Roots
open Module Filter Topology Set Metric Variation Adapted MatrixGroup
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}

def Regular (G : Subgroup (V ≃ₗ[ℝ] V)) (D : T) : Prop := ∀ α ∈ roots G T, α D ≠ 0

def Separates (D : T) (s : Set (T →ₗ[ℝ] ℝ)) : Prop :=
  Set.InjOn (fun μ : T →ₗ[ℝ] ℝ => μ D) s

theorem Torus.generic (t : Torus G T) (hg : ClosedGroup G) {s : Set (T →ₗ[ℝ] ℝ)} (hs : s.Finite) :
    ∃ D : T, Regular G D ∧ Separates D (hWeights T ∪ s) := by
  obtain ⟨H,h⟩ := generic_direction ((t.finite_adjoint hg).union (t.finite_horizontal.union hs))
  refine ⟨H,fun α a e => a.2 (h ?_ ?_ e),h.mono ?_⟩
  · exact mem_insert_of_mem _ (Or.inl a.1)
  · exact mem_insert _ _
  · intro μ m
    exact mem_insert_of_mem _ (Or.inr m)

theorem Regular.neg (h : Regular G D) : Regular G (-D) := by
  intro α a
  rw [map_neg]
  exact neg_ne_zero.mpr (h _ a)

theorem Regular.nonzero (h : Regular G D) (n : α ≠ 0) (a : X ∈ rootSpace G T α) (x : X ≠ 0) :
    α D ≠ 0 := h α ⟨mem_adjointWeights.mpr ⟨X,a,x⟩,n⟩

theorem Torus.centraliser (t : Torus G T) (hg : ClosedGroup G) (r : Regular G D)
    (x : X ∈ alg G) (c : br D.val X = 0) : X ∈ rootSpace G T 0 := by
  refine ⟨x,fun H => ?_⟩
  rw [LinearMap.zero_apply,zero_smul]
  have o (α) (Y) (y : Y ∈ rootSpace G T α) : frob (br H.val X) Y = 0 := by
    rw [frob_br,t.sym H.property,y.2 H,map_smul,smul_eq_mul]
    by_cases z : α = 0
    · rw [z,LinearMap.zero_apply,zero_mul]
    by_cases b : Y = 0
    · rw [b,map_zero,mul_zero]
    have e := frob_br D.val X Y
    rw [c,map_zero,LinearMap.zero_apply,t.sym D.property,y.2 D,map_smul,smul_eq_mul] at e
    rw [(mul_eq_zero.mp e.symm).resolve_left (r.nonzero z y b),mul_zero]
  apply frob_zero
  exact t.root_induction hg (motive := fun Z => frob (br H.val X) Z = 0)
    (hg.bracket (t.le H.property) x) o (map_zero _) (fun Y Z u v => by rw [map_add,u,v,add_zero])

theorem Torus.symmetric_centraliser (t : Torus G T) (hg : ClosedGroup G) (r : Regular G D)
    (x : X ∈ alg G) (s : X† = X) (c : br D.val X = 0) : X ∈ T :=
  t.of_neutral (t.centraliser hg r x c) s

end QINilpotent.PaperII.Roots
