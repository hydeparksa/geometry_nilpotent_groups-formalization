module

public import QINilpotent.PaperI.ExampleHeis.Ordinary
public import QINilpotent.PaperI.ExampleImplicit.Smooth
public import QINilpotent.PaperI.ExampleTwist.Profile

/-! Periodic functions supported away from both edges of a strip. These elementary bounds are shared by both Heisenberg constructions. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Contact
open Module Set Filter Topology
open scoped ContDiff
open Heis (Plane V area)
open Real Metric
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def middle : Set ℝ := Icc (1/8) (7/8)

def Periodic (f : Plane → E) := ∀ x y, f (x+2*Real.pi,y) = f (x,y)
def Flat (f : Plane → E) := ∀ p : Plane, p.2 ∉ middle → f p = 0

structure Strip (f : Plane → E) : Prop where
  smooth : ContDiff ℝ ∞ f
  period : Periodic f
  flat : Flat f

variable {f : Plane → E}

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem Periodic.reduce (h : Periodic f) (p : Plane) :
    ∃ t ∈ Ico (0:ℝ) (2*Real.pi), f p = f (t,p.2) := by
  have hp : Function.Periodic (fun x => f (x,p.2)) (2*Real.pi) := fun x => h x p.2
  simpa only [zero_add] using hp.exists_mem_Ico (by positivity) p.1 0

theorem Periodic.diff (h : Periodic f) : Periodic (fderiv ℝ f) := by
  have eq : (fun p : Plane => f (p+(2*Real.pi,0))) = f := by
    funext p
    change f (p.1+2*Real.pi,p.2+0) = _
    rw [add_zero,h]
  intro x y
  have he := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := (x,y)) (2*Real.pi,0)
  rw [eq] at he
  change fderiv ℝ f (x,y) = fderiv ℝ f (x+2*Real.pi,y+0) at he
  rwa [add_zero,eq_comm] at he

theorem Flat.diff (h : Flat f) : Flat (fderiv ℝ f) := by
  intro p hp
  have eq : f =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [continuous_snd.continuousAt.eventually (isClosed_Icc.isOpen_compl.mem_nhds hp)]
      with q hq
    exact h q hq
  rw [eq.fderiv_eq,fderiv_fun_const]

theorem Strip.diff (h : Strip f) : Strip (fderiv ℝ f) :=
  ⟨h.smooth.fderiv_right (by simp),h.period.diff,h.flat.diff⟩

omit [NormedSpace ℝ E] in
theorem uniform (hp : Periodic f) (hf : Flat f) (hc : Continuous f) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x, ‖f x‖ ≤ K := by
  obtain ⟨K,hK⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0:ℝ) (2*Real.pi) ×ˢ middle)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 K,le_max_left _ _,fun p => ?_⟩
  by_cases h : p.2 ∈ middle
  · obtain ⟨x,hx,he⟩ := hp.reduce p
    rw [he]
    exact (hK (x,p.2) ⟨Ico_subset_Icc_self hx,h⟩).trans (le_max_right _ _)
  rw [hf _ h,norm_zero]
  exact zero_le_one.trans (le_max_left _ _)

theorem Strip.lip (h : Strip f) : ∃ K : ℝ≥0, LipschitzWith K f := by
  obtain ⟨K,hK,hb⟩ := uniform h.diff.period h.diff.flat h.diff.smooth.continuous
  exact ⟨⟨K,zero_le_one.trans hK⟩,lipschitzWith_of_nnNorm_fderiv_le
    (h.smooth.differentiable (by simp)) fun x => hb x⟩

end QINilpotent.PaperI.Examples.Contact
