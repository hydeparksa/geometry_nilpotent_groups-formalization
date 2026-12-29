module

public import QINilpotent.PaperI.Cones.Leaf

/-! Paper I §8, le:qual, before normalisation. In the case C = 0,
apply the translation comparison first to the internal kernel of P₀
and then to P₀ itself. Only the second step can need Input (1). -/
@[expose] public section
namespace QINilpotent.PaperI.Cones
open PaperII MeasureTheory Measure NNReal TopologicalSpace Module

universe u v w

variable {G : Type u} {L : Type v} {V : Type w}
    [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) {E : Submodule ℝ V}
    {B : G ≃ G} {K J : ℝ≥0} {a : V →ₗ[ℝ] V} {o : G}

/-- The least invariant subspace containing all horizontal displacements. -/
def displacement (B : G ≃ G) (a : V →ₗ[ℝ] V) : Submodule ℝ V :=
  sInf {F | invariantUnder (fullGroup H.horizontal) F ∧
    ∀ x, H.horizontal.p (B x) - a (H.horizontal.p x) ∈ F}

omit [IsIsometricSMul G G] [FiniteDimensional ℝ V] in
theorem mem_displacement (x : G) :
    H.horizontal.p (B x) - a (H.horizontal.p x) ∈ displacement H B a :=
  Submodule.mem_sInf.mpr fun _ h => h.2 x

omit [IsIsometricSMul G G] [FiniteDimensional ℝ V] in
theorem invariant_displacement :
    invariantUnder (fullGroup H.horizontal) (displacement H B a) := by
  intro g hg
  ext x
  obtain ⟨x,rfl⟩ := g.surjective x
  rw [map_member]
  have keep (F : Submodule ℝ V) (inv : invariantUnder (fullGroup H.horizontal) F) :
      g x ∈ F ↔ x ∈ F := by
    have eq : g x ∈ F.map g.toLinearMap ↔ x ∈ F := map_member
    rwa [inv g hg] at eq
  rw [displacement,Submodule.mem_sInf,Submodule.mem_sInf]
  exact ⟨fun h F m => (keep F m.1).mpr (h F m),fun h F m => (keep F m.1).mp (h F m)⟩

omit [IsIsometricSMul G G] in
theorem tensor_action (g : V ≃ₗ[ℝ] V) (hg : g ∈ fullGroup H.horizontal) :
    ∃ k : L ≃ₗ[ℝ] L, ∀ x y z, H.tensor.T (g x) (g y) (g z) = k (H.tensor.T x y z) := by
  obtain ⟨A,h,lift⟩ := hg
  exact (H.tensor_equiv (A := A.toMonoidHom) (a := g.toLinearMap)
    h.cont A.injective lift).2

theorem displacement_le_comparison (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm)
    (one : B 1 = 1) (ha : blockAt H.horizontal B o a) (hc : H.tensor.common = ⊥)
    (inv : invariantUnder (fullGroup H.horizontal) E)
    (branch : (∀ x ∈ E, ∀ y ∈ E, ∀ z ∈ E, H.tensor.T x y z = 0) ∨
      ((∀ x ∈ E, ∀ y, ∀ z ∈ H.tensor.restricted E, H.tensor.T x y z = 0) ∧
        affineLeaf H.horizontal E (H.tensor.restricted E))) :
    displacement H B a ≤ H.tensor.comparison E := by
  refine sInf_le ⟨comparison_invariant H.tensor _ ?_ inv,
    translation_comparison H hf hi one ha hc inv branch⟩
  exact tensor_action H

theorem stable_displacement (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm)
    (one : B 1 = 1) (ha : blockAt H.horizontal B o a) (hc : H.tensor.common = ⊥) :
    displacement H B a ≤ H.tensor.comparison (H.tensor.restricted (displacement H B a)) := by
  refine displacement_le_comparison H hf hi one ha hc
    (invariant_restricted H.tensor _ ?_ (invariant_displacement H))
    (.inl fun _ hx _ hy _ hz => hx.2 _ hy.1 _ hz.1)
  exact tensor_action H

/-- The third tensor vanishes on P₀ × V × P₀. -/
theorem displacement_triple
    (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm)
    (one : B 1 = 1) (ha : blockAt H.horizontal B o a) (hc : H.tensor.common = ⊥) :
    displacement H B a ≤ H.tensor.comparison (displacement H B a) := by
  refine displacement_le_comparison H hf hi one ha hc (invariant_displacement H) ?_
  by_cases h : H.tensor.restricted (displacement H B a) = displacement H B a
  · exact .inl (internal_zero h)
  have st := stable_displacement H hf hi one ha hc
  exact .inr ⟨fun _ hx => st hx,affine_leaf H st⟩

end QINilpotent.PaperI.Cones
