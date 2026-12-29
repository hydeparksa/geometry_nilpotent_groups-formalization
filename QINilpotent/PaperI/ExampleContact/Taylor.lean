module

public import QINilpotent.PaperI.ExampleContact.Packet

/-! A uniform first order estimate in the parameter on every derivative of the strip field. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Contact
open Module Set Filter Topology
open scoped ContDiff
open Heis (Plane V area)
open Real Metric
open scoped NNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ t : ℝ} {f : ℝ → Plane → E}

namespace Packet
variable (h : Packet δ f)
include h

theorem taylor :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t, |t| ≤ δ/2 → ∀ p, ‖f t p - f 0 p‖ ≤ B * |t| := by
  let K := Icc (-δ/2) (δ/2) ×ˢ (Icc (0:ℝ) (2*Real.pi) ×ˢ middle)
  have hc : ∀ p ∈ K, ContDiffAt ℝ ∞ (Function.uncurry f) p := by
    rintro ⟨t,p⟩ ⟨ht,_⟩
    exact h.smooth t (h.shrunk (by simpa [abs_le,neg_div] using ht)) p
  have hd : ContinuousOn (fderiv ℝ (Function.uncurry f)) K :=
    fun p hp => ((hc p hp).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  have cv : Convex ℝ K := (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
  obtain ⟨B,hB⟩ := stripK.exists_bound_of_continuousOn hd
  refine ⟨max 1 B,le_max_left _ _,fun t ht p => ?_⟩
  have hs := h.slice (h.shrunk ht)
  have hz := h.slice (show |(0:ℝ)| < δ by simpa using h.pos)
  by_cases hp : p.2 ∈ middle
  · have per : Periodic (fun q => f t q - f 0 q) := fun x y => by simp only [hs.period x y,hz.period x y]
    obtain ⟨x,hx,he⟩ := per.reduce p
    have mem : (x,p.2) ∈ Icc (0:ℝ) (2*Real.pi) ×ˢ middle := ⟨Ico_subset_Icc_self hx,hp⟩
    have l := cv.norm_image_sub_le_of_norm_fderiv_le
      (fun p hp => (hc p hp).differentiableAt (by simp)) hB
      (show (0,x,p.2) ∈ K from ⟨⟨by linarith [h.pos],by linarith [h.pos]⟩,mem⟩)
      (show (t,x,p.2) ∈ K from ⟨by simpa [abs_le,neg_div] using ht,mem⟩)
    rw [he]
    simp only [Function.uncurry,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,sub_zero,
      norm_zero,max_eq_left (abs_nonneg t),Real.norm_eq_abs] at l
    exact l.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  rw [hs.flat _ hp,hz.flat _ hp,sub_self,norm_zero]
  exact mul_nonneg (zero_le_one.trans (le_max_left _ _)) (abs_nonneg _)

theorem higher (m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t, |t| ≤ δ/2 → ∀ p, ‖iteratedFDeriv ℝ m (f t) p‖ ≤ B := by
  induction m generalizing E with
  | zero => simpa only [norm_iteratedFDeriv_zero] using h.bounded
  | succ m ih => simpa only [norm_iteratedFDeriv_fderiv] using ih h.diff

end Packet

end QINilpotent.PaperI.Examples.Contact
