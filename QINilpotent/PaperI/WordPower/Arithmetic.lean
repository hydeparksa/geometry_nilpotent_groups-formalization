module

public import QINilpotent.PaperI.WordPower.Intrinsic

/-! The elementary operations on powers in intrinsic length. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] {D J : Subgroup G}
    {w z : G → ℝ≥0∞ → ℝ} {a b k : ℝ}

namespace PowerOn

theorem mono (h : PowerOn D w a)
    (le : ∀ g ∈ D, ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ → z g p ≤ w g p) :
    PowerOn D z a := by
  intro B hB
  obtain ⟨K,hK,hh⟩ := h B hB
  exact ⟨_,hK,fun n hn g hg p hp ht => (le g.val g.property p hp ht).trans (hh n hn g hg p hp ht)⟩

theorem restrict (h : PowerOn D w a) (le : J ≤ D) : PowerOn J w a := by
  let i := Subgroup.inclusion le
  have hc : Continuous i := continuous_subtypeVal.subtype_mk _
  intro B hB
  obtain ⟨K,hK,hh⟩ := h _ (hB.image hc)
  refine ⟨K,hK,fun n hn g hg => hh n hn (i g) ?_⟩
  rw [← Set.image_pow]
  exact mem_image_of_mem i hg

theorem const {K : ℝ≥0∞ → ℝ} (h : Allowance K) : PowerOn D (fun _ => K) 0 :=
  fun _ _ => ⟨_,h,fun _ _ _ _ _ _ _ => by simp⟩

theorem raise (h : PowerOn D w a) (hab : a ≤ b) : PowerOn D w b := by
  intro B hB
  obtain ⟨K,hK,hh⟩ := h B hB
  refine ⟨K,hK,fun n hn g hg p hp ht => (hh n hn g hg p hp ht).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hab) (hK.nonneg p)

theorem add (h : PowerOn D w a) (k : PowerOn D z a) :
    PowerOn D (fun g p => w g p + z g p) a := by
  intro B hB
  obtain ⟨K,hK,hh⟩ := h B hB
  obtain ⟨L,hL,hj⟩ := k B hB
  refine ⟨_,hK.add hL,fun n hn g hg p hp ht => ?_⟩
  rw [add_mul]
  exact add_le_add (hh n hn g hg p hp ht) (hj n hn g hg p hp ht)

theorem scale (h : PowerOn D w a) (hk : 0 ≤ k) :
    PowerOn D (fun g p => k * w g p) a := by
  intro B hB
  obtain ⟨K,hK,hh⟩ := h B hB
  refine ⟨_,hK.scale hk,fun n hn g hg p hp ht => ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hh n hn g hg p hp ht) hk

end PowerOn

namespace GainOn

theorem mono (h : GainOn D w)
    (le : ∀ g ∈ D, ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ → z g p ≤ w g p) : GainOn D z := by
  obtain ⟨a,ha,ha',h⟩ := h
  exact ⟨a,ha,ha',h.mono le⟩

theorem restrict (h : GainOn D w) (le : J ≤ D) : GainOn J w := by
  obtain ⟨a,ha,ha',h⟩ := h
  exact ⟨a,ha,ha',h.restrict le⟩

theorem const {K : ℝ≥0∞ → ℝ} (h : Allowance K) : GainOn D (fun _ => K) :=
  ⟨0,le_rfl,zero_lt_one,.const h⟩

theorem add (h : GainOn D w) (l : GainOn D z) : GainOn D (fun g p => w g p + z g p) := by
  obtain ⟨a,ha,ha',h⟩ := h
  obtain ⟨b,hb,hb',l⟩ := l
  exact ⟨max a b,le_max_of_le_left ha,max_lt ha' hb',
    (h.raise (le_max_left _ _)).add (l.raise (le_max_right _ _))⟩

theorem scale (h : GainOn D w) (hk : 0 ≤ k) : GainOn D (fun g p => k * w g p) := by
  obtain ⟨a,ha,ha',h⟩ := h
  exact ⟨a,ha,ha',h.scale hk⟩

end GainOn

end QINilpotent.PaperI.Scaling
