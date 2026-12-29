module

public import QINilpotent.PaperII.Pairs.Commutation

/-! The unused brackets span a fixed abelian subspace of
degree two, centralised by the chosen plane. -/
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

noncomputable def others (e : ExpChart G L) (i : V →ₗ[ℝ] L) (α β : T →ₗ[ℝ] ℝ) :=
  Submodule.span ℝ {z | ∃ (γ δ : T →ₗ[ℝ] ℝ) (u v : V),
    γ ∉ ({α,β} : Set _) ∧ Pair e i γ δ u v ∧ e.ad (i u) (i v) = z}

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem others_le
    (test : ∀ ⦃γ δ : T →ₗ[ℝ] ℝ⦄, ∀ ⦃u v⦄, γ ∉ ({α,β} : Set _) →
      Pair e i γ δ u v → e.ad (i u) (i v) ∈ M) : others e i α β ≤ M := by
  apply Submodule.span_le.mpr
  rintro _ ⟨_,_,_,_,g,k,rfl⟩
  exact test g k

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem others_layer : others e i α β ≤ stratum e i 1 :=
  others_le fun _ _ _ _ _ _ => mem_next_stratum _ (mem_first_stratum _ _ _)

omit [FiniteDimensional ℝ V] in
theorem others_fixed (m : Matching e i σ) (t : Acts H Y A) (f : σ Y = 0) :
    others e i α β ≤ Cut.eig A 0 := by
  refine others_le ?_
  intro γ δ u v _ k
  rw [← f,← m k.edge]
  exact t.bracket k.left k.right

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ L] in
theorem Pair.central (h : Pair e i α β x y) (m : Matching e i σ) (H : Stratified e D i c)
    (hw : w ∈ faceSpace {α,β}) (hz : z ∈ others e i α β) : e.ad (i w) z = 0 := by
  have t : others e i α β ≤ LinearMap.ker (e.ad (i w)).toLinearMap :=
    others_le fun _ _ _ _ g k => h.away k g m H hw
  exact t hz

theorem abelian (m : Matching e i σ) (l : CompactCase.Lines H T)
    {w z : L} (hw : w ∈ others e i α β) (hz : z ∈ others e i α β) : e.ad w z = 0 := by
  have t : others e i α β ≤ LinearMap.ker (e.ad w).toLinearMap := by
    refine others_le ?_
    intro γ δ u v _ h
    have d : others e i α β ≤ LinearMap.ker (e.ad (e.ad (i u) (i v))).toLinearMap :=
      others_le fun _ _ _ _ _ k => h.commute k l m
    change e.ad w (e.ad (i u) (i v)) = 0
    rw [ExpChart.ad_skew H.smooth,show e.ad _ w = 0 from d hw,neg_zero]
  exact t hz

end QINilpotent.PaperII.Pairs
