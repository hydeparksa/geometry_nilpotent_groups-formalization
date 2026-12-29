module

public import QINilpotent.PaperII.Pairs.Sums

/-! The trace dual of a maximal sum, translated by a scalar,
vanishes at all its endpoints and is strictly negative on every
other second-layer weight. -/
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

structure Separating (e : ExpChart G L) (i : V →ₗ[ℝ] L) (σ : T →ₗ[ℝ] ℝ) (Y : T) : Prop where
  zero : σ Y = 0
  neg : ∀ τ ∈ sums e i T, τ ≠ σ → τ Y < 0

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem Separating.identify (k : Separating e i σ Y) (h : Edge e i α β)
    (u : α Y = 0) (v : β Y = 0) : α+β = σ := by
  by_contra n
  have t := k.neg _ ⟨_,_,h,rfl⟩ n
  rw [LinearMap.add_apply,u,v,add_zero] at t
  exact lt_irrefl _ t

theorem identity (l : CompactCase.Lines H T) :
    ∃ I : T, ∀ α ∈ hWeights T, α I = 1 :=
  ⟨⟨1,l.centre.one (scalar_blocks H)⟩,fun _ h => at_one _ h⟩

theorem Peak.separate (p : Peak e i σ) (l : CompactCase.Lines H T) :
    ∃ Y : T, Separating e i σ Y ∧ ∀ α ∈ ends e i σ, α Y = 0 := by
  obtain ⟨I,hi⟩ := identity l
  have pair (τ) (h : τ ∈ sums e i T) : τ I = 2 := by
    obtain ⟨α,β,e,rfl⟩ := h
    rw [LinearMap.add_apply,hi _ e.left,hi _ e.right]
    norm_num
  let Y := sharp T σ - (σ (sharp T σ) / 2) • I
  refine ⟨Y,⟨?_,?_⟩,?_⟩
  · rw [show σ Y = _ from map_sub _ _ _,map_smul,smul_eq_mul,pair _ p.mem]
    ring
  · intro τ h ne
    have d := sharp_pos (sub_ne_zero.mpr ne)
    rw [LinearMap.sub_apply,map_sub,map_sub,map_sub,sharp_symm σ τ] at d
    unfold Y
    rw [map_sub,map_smul,smul_eq_mul,pair _ h]
    linarith [p.max τ h]
  · rintro α ⟨β,h,eq⟩
    unfold Y
    rw [map_sub,map_smul,smul_eq_mul,hi _ h.left,← eq,LinearMap.add_apply,map_add,
      map_add,map_add,sharp_symm β α,l.centre.sphere l.irr h.right h.left]
    ring

end QINilpotent.PaperII.Pairs
