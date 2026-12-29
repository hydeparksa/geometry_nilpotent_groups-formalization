module

public import QINilpotent.PaperI.WordLift.Projection

/-! Independence of projected endpoints gives a single map with Lipschitz restrictions to lines. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    {D : Dilations G} {K J : ℝ≥0}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ V]
variable {N M : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N] [IsIsometricSMul N N]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart N M} {j : V →ₗ[ℝ] M} {D' : Dilations N} {m : ℕ}
    (T : Stratified d D' j m)
variable {π : G →* N} (h : Flow.Graded d j e i π LinearMap.id)
variable {f : G → V} (hf : LipschitzWith K f)

include h hf H T in
theorem travel_map (indep : ∀ w w', wordPoint H w = wordPoint H w' →
    π (travel H f w) = π (travel H f w')) :
    ∃ F : G → N, (∀ w, F (wordPoint H w) = π (travel H f w)) ∧ F 1 = 1 ∧ Along H.horizontal F := by
  choose s hs using words_onto H
  let F (x : G) := π (travel H f (s x))
  have he (w : List V) : F (wordPoint H w) = π (travel H f w) := indep _ _ (hs _)
  have ho : F 1 = 1 := (he []).trans (map_one _)
  refine ⟨F,he,ho,fun x v => ?_⟩
  obtain ⟨w,rfl⟩ := words_onto H x
  obtain ⟨_,hπ⟩ := graded_lip H T h
  obtain ⟨_,hl⟩ := path_lip H.horizontal (wordPoint H w) v
  obtain ⟨_,⟨_,hb⟩,_⟩ := arc_spec H (hf.comp hl)
  let a := arc H (f ∘ path H.horizontal (wordPoint H w) v)
  have he' : F ∘ path H.horizontal (wordPoint H w) v =
      (fun t => π (travel H f w * a t)) := by
    funext t
    change F (wordPoint H ((t • v) :: w)) = _
    rw [he,travel_line H hf]
  rw [he']
  exact ⟨_,hπ.comp ((isometry_mul_left (travel H f w)).lipschitzWith.comp hb)⟩

end QINilpotent.PaperI.Geometry
