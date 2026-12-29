module

public import QINilpotent.PaperI.ExampleContact.Strip

/-! Smooth families of periodic strip displacements. The class is closed under all spatial derivatives. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Contact
open Module Set Filter Topology
open scoped ContDiff
open Heis (Plane V area)
open Real Metric
open scoped NNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ t : ℝ} {f : ℝ → Plane → E}

structure Packet (δ : ℝ) (f : ℝ → Plane → E) : Prop where
  pos : 0 < δ
  smooth : ∀ t, |t| < δ → ∀ p, ContDiffAt ℝ ∞ (Function.uncurry f) (t,p)
  period : ∀ t, |t| < δ → Periodic (f t)
  flat : ∀ t, |t| < δ → Flat (f t)

namespace Packet
variable (h : Packet δ f)
include h

theorem slice (ht : |t| < δ) : Strip (f t) := by
  refine ⟨?_,h.period t ht,h.flat t ht⟩
  rw [contDiff_iff_contDiffAt]
  intro p
  exact (h.smooth t ht p).comp p (contDiffAt_const.prodMk contDiffAt_id)

theorem diff : Packet δ (fun t => fderiv ℝ (f t)) := by
  refine ⟨h.pos,?_,fun t ht => (h.period t ht).diff,fun t ht => (h.flat t ht).diff⟩
  intro t ht p
  let g : (ℝ × Plane) → Plane → E := fun z q => f z.1 q
  have hc : ContDiffAt ℝ ∞ (Function.uncurry g) ((t,p),p) :=
    (h.smooth t ht p).comp ((t,p),p) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact hc.fderiv (g := Prod.snd) contDiffAt_snd (by simp)

theorem shrunk (ht : |t| ≤ δ/2) : |t| < δ := ht.trans_lt (by linarith [h.pos])

omit h in
theorem stripK : IsCompact (Icc (-δ/2) (δ/2) ×ˢ (Icc (0:ℝ) (2*Real.pi) ×ˢ middle)) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem bounded :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t, |t| ≤ δ/2 → ∀ p, ‖f t p‖ ≤ B := by
  have hc : ContinuousOn (Function.uncurry f)
      (Icc (-δ/2) (δ/2) ×ˢ (Icc (0:ℝ) (2*Real.pi) ×ˢ middle)) := by
    rintro ⟨t,p⟩ ⟨ht,_⟩
    exact (h.smooth t (h.shrunk (by simpa [abs_le,neg_div] using ht)) p).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := stripK.exists_bound_of_continuousOn hc
  refine ⟨max 1 B,le_max_left _ _,fun t ht p => ?_⟩
  have hs := h.slice (h.shrunk ht)
  by_cases hp : p.2 ∈ middle
  · obtain ⟨x,hx,he⟩ := hs.period.reduce p
    rw [he]
    exact (hB (t,x,p.2) ⟨by simpa [abs_le,neg_div] using ht,Ico_subset_Icc_self hx,hp⟩).trans
      (le_max_right _ _)
  rw [hs.flat _ hp,norm_zero]
  exact zero_le_one.trans (le_max_left _ _)

end Packet

end QINilpotent.PaperI.Examples.Contact
