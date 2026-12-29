module

public import QINilpotent.PaperI.WordLift.Words

/-! Continuity along each appended line and passage to the limit on each fixed word. -/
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
variable {f : G → V} (hf : LipschitzWith K f)

include hf

theorem travel_line (w : List V) (v : V) (t : ℝ) :
    travel H f ((t • v) :: w) =
      travel H f w * arc H (f ∘ path H.horizontal (wordPoint H w) v) t := by
  obtain ⟨_,hl⟩ := path_lip H.horizontal (wordPoint H w) v
  have he : f ∘ path H.horizontal (wordPoint H w) (t • v) =
      fun s => (f ∘ path H.horizontal (wordPoint H w) v) (t*s) := by
    funext s
    simp only [Function.comp_apply,path,smul_smul,mul_comm s t]
  rw [travel,he,arc_speed H (hf.comp hl),mul_one]

theorem travel_tendsto {I : Type*} {l : Filter I} {g : I → G → V}
    (hg : ∀ᶠ j in l, LipschitzWith J (g j))
    (ht : ∀ x, Tendsto (fun j => g j x) l (𝓝 (f x))) (w : List V) :
    Tendsto (fun j => travel H (g j) w) l (𝓝 (travel H f w)) := by
  induction w with
  | nil => exact tendsto_const_nhds
  | cons v w ih =>
    obtain ⟨_,hl⟩ := path_lip H.horizontal (wordPoint H w) v
    exact ih.mul (arc_tendsto H (hf.comp hl)
      (w := fun j => g j ∘ path H.horizontal (wordPoint H w) v)
      (hg.mono fun _ h => h.comp hl) (fun s => ht _) 1)

end QINilpotent.PaperI.Geometry
