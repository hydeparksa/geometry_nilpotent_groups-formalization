module

public import QINilpotent.PaperII.Face.Class

/-! Raising relative to a nearby regular direction. A root which
is already positive on the exposing direction kills the face. At
zero both the root and its transpose preserve the face. -/
@[expose] public section
namespace QINilpotent.PaperII.Face
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Forms Homology Euler Stratified Retract Detection Coercivity
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W]
    {G H : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {ρ : Rep G W} {v w : W} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ}
    {E F : Submodule ℝ V} {u : W} {S R : Set (T →ₗ[ℝ] ℝ)} {r s : ℝ} {Y₀ Z : T} {j : ℕ}

def Refines (G : Subgroup (V ≃ₗ[ℝ] V)) (Y₀ D : T) : Prop :=
  ∀ α ∈ roots G T, 0 < α D → 0 ≤ α Y₀

theorem refines_self (G : Subgroup (V ≃ₗ[ℝ] V)) (D : T) : Refines G D D :=
  fun _ _ h => h.le

theorem root_kills (f : Exposes Y₀ r S) (x : X ∈ rootSpace G T α) (a : 0 < α Y₀) :
    ∀ y ∈ faceSpace S, X y = 0 := by
  intro y hy
  refine face_induction (motive:=fun z => X z = 0) hy ?_ (map_zero X) ?_
  · intro μ m z hz
    by_contra n
    have d := f.bound _ (mem_weights.mpr ⟨_,root_shift x hz,n⟩)
    rw [LinearMap.add_apply,(f.on_face μ (f.subset m)).mp m] at d
    exact (lt_add_of_pos_right r a).not_ge d
  · intro z w g h
    rw [map_add,g,h,zero_add]

theorem root_preserves (f : Exposes Y₀ r S) (t : Torus G T)
    (x : X ∈ rootSpace G T α) (a : α Y₀ = 0) : X ∈ preserving (faceSpace S) := by
  intro y hy
  apply (f.full_eigenspace t).mpr
  have d := x.2 Y₀
  rw [a,zero_smul,br_eq,sub_eq_zero] at d
  change (Y₀.val * X) y = _
  rw [d,mul_apply_eq_comp,f.eigen hy,map_smul]

theorem leading_root (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G)
    (i : Intermediate G H) (f : Exposes Y₀ r S) (d : Refines G Y₀ D)
    (h : Carried ρ H (faceSpace S) j u) (l : Leading ρ D ν u w)
    (x : X ∈ rootSpace G T α) (a : 0 < α D) : ρ.d X w = 0 := by
  by_cases z : X = 0
  · rw [z,map_zero]; rfl
  have q : α ∈ roots G T := ⟨mem_adjointWeights.mpr ⟨X,x,z⟩,by
    rintro rfl; exact (lt_irrefl _ a)⟩
  rcases (d α q a).eq_or_lt with g|g
  · apply l.raised t hg p x a
    have m : X-X† ∈ alg (K G) :=
      hg.skew_iff.mpr ⟨(alg G).sub_mem x.1 (adj_alg hg p x.1),skew_difference X⟩
    have k := h.skew hg i m ((preserving (faceSpace S)).sub_mem (x:=X) (y:=X†) (root_preserves f t x g.symm)
      (root_preserves f t (t.adj_root hg p x) (by rw [LinearMap.neg_apply,← g,neg_zero])))
    rw [map_sub] at k
    exact sub_eq_zero.mp k
  · exact l.killed t hg p x (h.zero x.1 (root_kills f x g))

end QINilpotent.PaperII.Face
