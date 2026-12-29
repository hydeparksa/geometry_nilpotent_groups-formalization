module

public import QINilpotent.PaperII.Roots.Raising

/-! Triangular decomposition and the corresponding sum with the skew
algebra. The second sum is the infinitesimal form of compact transitivity. -/
@[expose] public section
namespace QINilpotent.PaperII.Roots
open Module Filter Topology Set Metric Variation Adapted MatrixGroup
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}

theorem Torus.triangular (t : Torus G T) (hg : ClosedGroup G) (r : Regular G D) :
    lowering G D ⊔ rootSpace G T 0 ⊔ raising G D = alg G := by
  apply le_antisymm (sup_le (sup_le (raising_le _ _) (root_le _ _ _)) (raising_le _ _))
  rw [← t.root_sum hg]
  apply iSup_le
  intro α X x
  by_cases z : X = 0
  · rw [z]; exact Submodule.zero_mem _
  by_cases n : α = 0
  · rw [n] at x
    exact Submodule.mem_sup_left (Submodule.mem_sup_right x)
  rcases (r.nonzero n x z).lt_or_gt with a|a
  · exact Submodule.mem_sup_left (Submodule.mem_sup_left (mem_lowering a x))
  · exact Submodule.mem_sup_right (mem_raising a x)

theorem Torus.raising_orthogonal (t : Torus G T) (x : X ∈ rootSpace G T α) (h : α D ≤ 0)
    (y : Y ∈ raising G D) : frob X Y = 0 := by
  induction y using raising_induction with
  | zero => rw [map_zero]
  | add B C _ _ u v => rw [map_add,u,v,add_zero]
  | mem β k B b => exact t.root_orthogonal (fun e => by rw [e] at h; exact k.not_ge h) x b

theorem Torus.opposite (t : Torus G T) (x : X ∈ lowering G D) (y : Y ∈ raising G D) :
    frob X Y = 0 := by
  unfold lowering at x
  induction x using raising_induction with
  | zero => rw [map_zero,LinearMap.zero_apply]
  | add B C _ _ u v => rw [map_add,LinearMap.add_apply,u,v,add_zero]
  | mem α k A a =>
    rw [map_neg,neg_pos] at k
    exact t.raising_orthogonal a k.le y

theorem Torus.raising_disjoint (t : Torus G T) (D : T) :
    Disjoint (lowering G D ⊔ rootSpace G T 0) (raising G D) := by
  apply Submodule.disjoint_def.mpr
  intro X x y
  obtain ⟨A,a,B,b,rfl⟩ := Submodule.mem_sup.mp x
  apply frob_zero
  rw [map_add frob,LinearMap.add_apply,t.opposite a y,
    t.raising_orthogonal b (le_refl 0) y,add_zero]

theorem Torus.lowering_disjoint (t : Torus G T) (D : T) :
    Disjoint (lowering G D) (rootSpace G T 0) := by
  apply Submodule.disjoint_def.mpr
  intro X x y
  exact frob_zero (t.raising_orthogonal y (le_refl 0) x)

theorem Torus.compact_sum (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G)
    (r : Regular G D) : alg (K G) ⊔ rootSpace G T 0 ⊔ raising G D = alg G := by
  have k : alg (K G) ≤ alg G := fun _ h => (hg.skew_iff.mp h).1
  apply le_antisymm (sup_le (sup_le k (root_le _ _ _)) (raising_le _ _))
  rw [← t.triangular hg r]
  refine sup_le (sup_le ?_ (le_sup_right.trans le_sup_left)) le_sup_right
  intro X x
  have y := t.adj_lowering hg p x
  have z : X - X† ∈ alg (K G) := hg.skew_iff.mpr
    ⟨(alg G).sub_mem (raising_le _ _ x) (raising_le _ _ y),
      by rw [map_sub,ContinuousLinearMap.adjoint_adjoint,neg_sub]⟩
  exact Submodule.mem_sup.mpr ⟨_,Submodule.mem_sup_left z,_,y,sub_add_cancel _ _⟩

end QINilpotent.PaperII.Roots
