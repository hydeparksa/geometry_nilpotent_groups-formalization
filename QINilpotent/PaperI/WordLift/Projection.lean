module

public import QINilpotent.PaperI.WordLift.Limits

/-! The lifted word projects to the prescribed ordinary endpoint. -/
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

include h hf in
theorem travel_over {F : G → N} (hl : LipschitzWith J F) (one : F 1 = 1)
    (hp : ∀ x, T.horizontal.p (F x) = f x) (w : List V) :
    π (travel H f w) = F (wordPoint H w) := by
  obtain ⟨_,hπ⟩ := graded_lip H T h
  induction w with
  | nil => simp [travel,wordPoint,one]
  | cons v w ih =>
    let x := wordPoint H w
    let a := path H.horizontal x v
    let b := arc H (f ∘ a)
    obtain ⟨_,ha⟩ := path_lip H.horizontal x v
    obtain ⟨ho,⟨_,hb⟩,hq⟩ := arc_spec H (hf.comp ha)
    have h₀ : a 0 = x := by simp [a,path,Horizontal.lift,e.zero]
    have h₁ : a 1 = x * H.horizontal.lift v := by simp [a,path]
    have ht : LipschitzWith _ b := hb
    have hu := (isometry_mul_left (F x)).lipschitzWith.comp (hπ.comp ht)
    have eq : (fun t => F x * π (b t)) = F ∘ a := by
      refine lifts_eq T hu (hl.comp ha) (by simp [b,ho,a,path,Horizontal.lift,e.zero]) ?_
      intro t
      rw [T.horizontal.add,h.horizontal T H,LinearMap.id_apply,Function.comp_apply,hp,hp]
      change _ + H.horizontal.p (arc H (f ∘ path H.horizontal x v) t) = _
      rw [hq]
      change f x + (f (a t) - f (a 0)) = f (a t)
      rw [h₀]
      abel
    rw [travel,map_mul,ih,wordPoint]
    exact (congrFun eq 1).trans (congrArg F h₁)

end QINilpotent.PaperI.Geometry
