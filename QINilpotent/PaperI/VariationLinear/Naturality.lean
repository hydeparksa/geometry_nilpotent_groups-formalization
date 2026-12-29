module

public import QINilpotent.PaperI.VariationLinear.Action

/-! Substitutions in the source act on every letter. Substitutions in the target act on the lifted endpoint. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Variation
open Module Set
open PaperII Filter Topology Metric
open scoped NNReal ContDiff Pointwise

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]

variable (U : Substitution H) [IsIsometricSMul G G]

omit [IsIsometricSMul G G] [FiniteDimensional ℝ V] in
theorem travel_pre (A : V →ₗ[ℝ] V) (f : G → V) (w : List V) :
    travel H (f ∘ U.act A) w = travel H f (w.map A) := by
  induction w with
  | nil => rfl
  | cons v w ih =>
    have eq : (f ∘ U.act A) ∘ path H.horizontal (wordPoint H w) v =
        f ∘ path H.horizontal (wordPoint H (w.map A)) (A v) := by
      funext t
      simp only [Function.comp_apply,path,map_word U,map_mul,U.lift,map_smul]
    rw [List.map_cons,travel,travel,ih,eq]

theorem travel_post (A : V →ₗ[ℝ] V) {K : ℝ≥0} {f : G → V} (hf : LipschitzWith K f) (w : List V) :
    travel H (A ∘ f) w = U.act A (travel H f w) := by
  induction w with
  | nil => simp [travel]
  | cons v w ih =>
    obtain ⟨_,hp⟩ := path_lip H.horizontal (wordPoint H w) v
    rw [travel,travel,ih,map_mul,Function.comp_assoc,map_arc U A (hf.comp hp)]
    rfl

theorem travel_linear (A : V →ₗ[ℝ] V) (w : List V) :
    travel H (A ∘ H.horizontal.p) w = U.act A (wordPoint H w) := by
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  obtain ⟨_,hp⟩ := H.horizontal.proj_lip
  rw [travel_post U A hp,projected_travel]

end QINilpotent.PaperI.Geometry.Variation
