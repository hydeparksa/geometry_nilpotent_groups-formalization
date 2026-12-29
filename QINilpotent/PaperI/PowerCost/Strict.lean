module

public import QINilpotent.PaperI.PowerCost.Scale

/-! Strict gains survive finite sums and comparison of adjacent scales. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {f g : ℝ → ℝ≥0∞ → ℝ} {a b h k : ℝ}

namespace Below

theorem zero (h : ℝ) : Below h (fun _ _ => 0) :=
  (Cost.zero (h-1)).below (by linarith)

theorem mono (hf : Below h f)
    (he : ∀ r : ℝ, 1 ≤ r → ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ → g r p ≤ f r p) :
    Below h g := by
  obtain ⟨a,ha,hf⟩ := hf
  exact ⟨a,ha,hf.mono he⟩

theorem raise (hf : Below h f) (hh : h ≤ k) : Below k f := by
  obtain ⟨a,ha,hf⟩ := hf
  exact ⟨a,ha.trans_le hh,hf⟩

theorem cost (hf : Below h f) : Cost h f := by
  obtain ⟨_,ha,hf⟩ := hf
  exact hf.raise ha.le

theorem add (hf : Below h f) (hg : Below h g) : Below h (fun r p => f r p + g r p) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  exact ⟨max a b,max_lt ha hb,(hf.raise (le_max_left _ _)).add (hg.raise (le_max_right _ _))⟩

theorem scale (hf : Below h f) (hb : 0 ≤ b) : Below h (fun r p => b * f r p) := by
  obtain ⟨a,ha,hf⟩ := hf
  exact ⟨a,ha,hf.scale hb⟩

theorem power (hf : Below h f) (b : ℝ) : Below (h+b) (fun r p => r ^ b * f r p) := by
  obtain ⟨a,ha,hf⟩ := hf
  exact ⟨a+b,by linarith,hf.power b⟩

theorem sum {ι : Type*} {s : Finset ι} {u : ι → ℝ → ℝ≥0∞ → ℝ}
    (hu : ∀ i ∈ s, Below h (u i)) : Below h (fun r p => ∑ i ∈ s, u i r p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero h
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hu i (by simp)).add (ih fun j hj => hu j (Finset.mem_insert_of_mem hj))

theorem ratio (hf : Below h f) (hh : 0 < h) :
    ∃ a, 0 ≤ a ∧ a < 1 ∧ Cost (h*a) f := by
  obtain ⟨a,ha,hf⟩ := hf
  refine ⟨max 0 a / h,by positivity,(div_lt_iff₀ hh).mpr ?_,hf.raise ?_⟩
  · rw [one_mul]; exact max_lt hh ha
  · rw [mul_div_cancel₀ _ hh.ne']; exact le_max_right _ _

end Below

def CloseAt (h : ℝ) (f g : ℝ → ℝ≥0∞ → ℝ) :=
  Below h (fun r p => |f r p - g r p|)

namespace CloseAt

theorem symm (u : CloseAt h f g) : CloseAt h g f :=
  Below.mono u (fun _ _ _ _ _ => (abs_sub_comm _ _).le)

theorem trans {z} (u : CloseAt h f g) (v : CloseAt h g z) : CloseAt h f z :=
  (Below.add u v).mono fun _ _ _ _ _ => abs_sub_le _ _ _

theorem transfer (u : CloseAt h f g) (v : Below h g) : Below h f :=
  (Below.add u v).mono fun r _ p _ _ => by linarith [le_abs_self (f r p - g r p)]

theorem scale (u : CloseAt h f g) (ha : 0 ≤ a) :
    CloseAt h (fun r p => a * f r p) (fun r p => a * g r p) := by
  unfold CloseAt
  simp_rw [← mul_sub,abs_mul,abs_of_nonneg ha]
  exact Below.scale u ha

end CloseAt

end QINilpotent.PaperI.Scaling
