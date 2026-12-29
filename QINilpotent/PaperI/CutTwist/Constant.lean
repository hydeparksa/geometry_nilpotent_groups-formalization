module

public import QINilpotent.PaperI.CutTwist.Generator

/-! A vector with all infinitesimal derivatives zero is invariant. -/
@[expose] public section
namespace QINilpotent.PaperI.Cuts
open Module Set
open Filter Topology PaperII.Weak
open scoped RealInnerProductSpace ContDiff

universe u

variable {G : Type*} [Group G] [TopologicalSpace G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E}
namespace Action
variable {a : L} {x x' y y' : E}

theorem HasD.line (h : S.HasD e a x x') (t : ℝ) :
    HasDerivAt (fun s : ℝ => S.T (e.exp (s • a)) x) (S.T (e.exp (t • a)) x') t := by
  unfold HasD at h
  have hh := (S.T (e.exp (t • a))).hasFDerivAt.comp_hasDerivAt (0:ℝ) h
  rw [hasDerivAt_iff_tendsto_slope_zero] at hh ⊢
  simpa only [Function.comp_def,zero_add,zero_smul,e.zero,S.one,e.line,S.mul] using hh

theorem fixed_of_zero (h : ∀ a, S.HasD e a x 0) : ∀ g, S.T g x = x := by
  intro g
  obtain ⟨a,rfl⟩ := e.exp.surjective g
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => S.T (e.exp (s • a)) x) 0 t := by
    simpa only [map_zero] using (h a).line t
  simpa only [one_smul,zero_smul,e.zero,S.one,smul_zero,add_zero] using primitive_constant hd 1

theorem free_unique {M : Space S} (hf : M.W ≤ (Space.fixed S ⊤).Wᗮ)
    (hx : x ∈ M.W) (hy : y ∈ M.W) (d : L → E)
    (h : ∀ a, S.HasD e a x (d a)) (k : ∀ a, S.HasD e a y (d a)) : x = y := by
  have hi : x-y ∈ (Space.fixed S ⊤).W := by
    refine (Space.mem_fixed _ _).mpr fun g _ => fixed_of_zero (e := e) ?_ g
    intro a
    simpa only [sub_self] using (h a).sub (k a)
  exact sub_eq_zero.mp <| inner_self_eq_zero.mp <|
    (Submodule.mem_orthogonal _ _).mp (hf (M.W.sub_mem hx hy)) _ hi

end Action

end QINilpotent.PaperI.Cuts
