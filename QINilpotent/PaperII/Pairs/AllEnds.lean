module

public import QINilpotent.PaperII.Pairs.Escape

/-! First retain every endpoint, irrespective of linear
relations between the brackets. Unused neutral horizontal lines have
zero bracket with all neutral horizontal vectors. -/
@[expose] public section
namespace QINilpotent.PaperII.Pairs
open Module Filter Topology Set Metric Variation Adapted Homology Retract MatrixGroup Roots Orbit Centre CompactCase
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {T : Submodule ℝ (V →L[ℝ] V)} {α β : T →ₗ[ℝ] ℝ}
    {γ δ σ τ : T →ₗ[ℝ] ℝ} {Y Z : T} {x y u v w : V} {z : L}
    {S R : Set (T →ₗ[ℝ] ℝ)} {E : Submodule ℝ V} {M U : Submodule ℝ L}

def unused (e : ExpChart G L) (i : V →ₗ[ℝ] L) (σ : T →ₗ[ℝ] ℝ) (Y : T) :=
  {α : T →ₗ[ℝ] ℝ | α Y = 0 ∧ α ∉ ends e i σ}

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ L]

theorem unused_commutes (k : Separating e i σ Y) (f : ∀ γ ∈ S, γ Y = 0)
    (hx : x ∈ faceSpace (unused e i σ Y)) (hy : y ∈ faceSpace S) :
    e.ad (i x) (i y) = 0 := by
  refine face_induction (motive := fun v => e.ad (i v) (i y) = 0) hx ?_ (by simp) ?_
  · rintro α ⟨z,n⟩ v hv
    refine face_induction (motive := fun w => e.ad (i v) (i w) = 0) hy ?_ (by simp) ?_
    · intro β b w hw
      by_contra ne
      have h : Edge e i α β := ⟨_,hv,_,hw,ne⟩
      exact n ⟨_,h,k.identify h z (f _ b)⟩
    · intro a b p q; rw [map_add,map_add,p,q,zero_add]
  · intro a b p q; rw [map_add,map_add e.ad,add_apply,p,q,zero_add]

theorem all_choice (H : Stratified e D i c) (k : Separating e i σ Y)
    (f : ∀ γ ∈ ends e i σ, γ Y = 0) :
    Choice e i σ Y (ends e i σ) ((faceSpace (unused e i σ Y)).map i) := by
  refine ⟨k,?_,f,?_,?_⟩
  · rintro α ⟨β,h,t⟩
    exact ⟨β,⟨α,h.flip H,(add_comm _ _).trans t⟩,h,t⟩
  · intro α _ z n x hx
    exact ⟨x,in_face (S := unused e i σ Y) ⟨z,n⟩ hx,rfl⟩
  · intro α β eq n x hx y hy
    by_cases h : e.ad (i x) (i y) = 0
    · rw [h]; exact Submodule.zero_mem _
    exact (n ⟨_,⟨_,hx,_,hy,h⟩,eq⟩).elim

end QINilpotent.PaperII.Pairs
