module

public import QINilpotent.PaperI.Residual.Space

/-! One exponent controls all rows on the quotient by the remaining directions. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {G U : Type*} [Group G] [TopologicalSpace G] [AddCommGroup U] [Module ℝ U]
    {D J : Subgroup G} {w z : Dual ℝ U → G → ℝ≥0∞ → ℝ} {a : ℝ} {f : Dual ℝ U}
    {x : U} {B : Submodule ℝ U}

def ModPower (D : Subgroup G) (w : Dual ℝ U → G → ℝ≥0∞ → ℝ) (B : Submodule ℝ U)
    (a : ℝ) := ∀ f ∈ B.dualAnnihilator, PowerOn D (w f) a

def ModGain (D : Subgroup G) (w : Dual ℝ U → G → ℝ≥0∞ → ℝ) (B : Submodule ℝ U) :=
  ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧ ModPower D w B a

theorem ModGain.le (h : ModGain D w B) : remaining D w ≤ B := by
  obtain ⟨a,ha,ha',h⟩ := h
  have hh : remaining D w ≤ B.dualAnnihilator.dualCoannihilator := by
    intro x hx
    apply (Submodule.mem_dualCoannihilator _).mpr
    exact fun f hf => mem_remaining.mp hx f ⟨a,ha,ha',h f hf⟩
  rwa [Subspace.dualAnnihilator_dualCoannihilator_eq] at hh

theorem uniform_gain (s : Finset (Dual ℝ U)) (h : ∀ f ∈ s, GainOn D (w f)) :
    ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧ ∀ f ∈ s, PowerOn D (w f) a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,le_rfl,zero_lt_one,by simp⟩
  | insert i s hi ih =>
    obtain ⟨a,ha,ha',k⟩ := ih fun f hf => h f (Finset.mem_insert_of_mem hf)
    obtain ⟨b,hb,hb',j⟩ := h i (by simp)
    refine ⟨max a b,le_max_of_le_left ha,max_lt ha' hb',fun f hf => ?_⟩
    rcases Finset.mem_insert.mp hf with rfl | hf
    · exact j.raise (le_max_right _ _)
    · exact (k f hf).raise (le_max_left _ _)

namespace RowSize
variable (h : RowSize D w)

include h

theorem span {s : Set (Dual ℝ U)} (ha : 0 ≤ a) (hs : ∀ f ∈ s, PowerOn D (w f) a)
    (hf : f ∈ Submodule.span ℝ s) : PowerOn D (w f) a := by
  induction hf using Submodule.span_induction with
  | mem l hl => exact hs l hl
  | zero =>
    exact ((PowerOn.const (.const 0 le_rfl)).raise ha).mono
      (fun g hg p hp ht => (h.zero g hg p hp ht).le)
  | add y z _ _ k l => exact (k.add l).mono (h.add y z)
  | smul t z _ l =>
    exact (l.scale (abs_nonneg t)).mono
      (fun g hg p hp ht => (h.smul t z g hg p hp ht).le)

theorem remaining_gain [FiniteDimensional ℝ U] : ModGain D w (remaining D w) := by
  let s := {f | GainOn D (w f)}
  obtain ⟨t,ht,eq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℝ) s).mp
    (Module.Finite.iff_fg.mp inferInstance)
  obtain ⟨a,ha,ha',hh⟩ := uniform_gain (D := D) (w := w) t (fun _ hf => ht hf)
  refine ⟨a,ha,ha',fun f hf => ?_⟩
  rw [remaining,Subspace.dualCoannihilator_dualAnnihilator_eq,eq] at hf
  exact h.span (s := ↑t) ha hh hf

theorem least [FiniteDimensional ℝ U] : ModGain D w B ↔ remaining D w ≤ B := by
  refine ⟨ModGain.le,fun hB => ?_⟩
  obtain ⟨a,ha,ha',hh⟩ := h.remaining_gain
  exact ⟨a,ha,ha',fun f hf => hh f (Submodule.dualAnnihilator_anti hB hf)⟩

end RowSize

end QINilpotent.PaperI.Scaling
