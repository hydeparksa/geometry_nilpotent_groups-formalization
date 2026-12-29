module

public import QINilpotent.PaperII.Pairs.Others

/-! A dependent bracket commutes with every horizontal line.
A non-zero triple therefore supplies a pair whose bracket is
independent of all the others. -/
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

theorem Pair.dependent (h : Pair e i α β x y) (m : Matching e i σ)
    (l : CompactCase.Lines H T) (dep : e.ad (i x) (i y) ∈ others e i α β) (w : V) :
    e.ad (i w) (e.ad (i x) (i y)) = 0 := by
  induction w using l.centre.commuting.weight_induction with
  | zero => simp
  | add v w f g => rw [map_add,map_add e.ad,add_apply,f,g,zero_add]
  | mem γ v hv =>
    by_cases g : γ ∈ ({α,β} : Set _)
    · exact h.central m H (in_face g hv) dep
    exact h.off m H g hv

theorem independent (l : CompactCase.Lines H T) (m : Matching e i σ)
    (nz : ∃ x y z, H.tensor.T x y z ≠ 0) :
    ∃ (α β : T →ₗ[ℝ] ℝ) (x y : V), Pair e i α β x y ∧
      e.ad (i x) (i y) ∉ others e i α β := by
  by_contra! h
  obtain ⟨x,y,z,ne⟩ := nz
  apply ne
  change e.ad (i y) (i z) ∈ LinearMap.ker (e.ad (i x)).toLinearMap
  refine brackets l ?_ y z
  intro α β v hv w hw n
  have k : Pair e i α β v w := ⟨hv,hw,n⟩
  exact k.dependent m l (h α β v w k) x

theorem Pair.selection (h : Pair e i α β x y) (l : CompactCase.Lines H T)
    (m : Matching e i σ) (ne : e.ad (i x) (i y) ∉ others e i α β)
    (t : Acts H Y A) (f : ∀ γ ∈ ({α,β} : Set _), γ Y = 0) :
    Cut.Selection H A (faceSpace {α,β}) (ℝ ∙ e.ad (i x) (i y)) (others e i α β) := by
  have z : σ Y = 0 := by
    rw [← m h.edge,LinearMap.add_apply,f α (by simp),f β (by simp),zero_add]
  refine ⟨fun _ a => t.fix f a,fun _ a _ b => h.bracket l a b,others_fixed m t z,
    Cut.graded_sub H others_layer,?_,fun _ a _ b => abelian m l a b,fun _ a _ b => h.central m H a b⟩
  intro w hw _ k
  rw [H.layer_eq (others_layer hw)] at k
  exact Submodule.disjoint_def.mp (Submodule.disjoint_span_singleton.mpr (fun b => (ne b).elim))
    w hw k

end QINilpotent.PaperII.Pairs
