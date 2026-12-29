module

public import QINilpotent.PaperI.LoopLength.Transfer

/-! Infima of admissible powers. All endpoints are nonnegative and an endpoint may fail to be attained. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers

noncomputable def threshold (P : ℝ → Prop) : ℝ := sInf {r | 0 ≤ r ∧ P r}

structure Height (P : ℝ → Prop) : Prop where
  witness : ∃ r, 0 ≤ r ∧ P r
  mono : ∀ {s t}, s ≤ t → P s → P t

namespace Height
variable {P Q : ℝ → Prop} (h : Height P) {s t : ℝ}

include h in
theorem nonneg : 0 ≤ threshold P := le_csInf h.witness fun _ hz => hz.1

theorem le (hs : 0 ≤ s) (hp : P s) : threshold P ≤ s :=
  csInf_le ⟨0,fun _ hz => hz.1⟩ ⟨hs,hp⟩

include h

theorem above (hs : threshold P < s) : P s := by
  obtain ⟨t,ht,le⟩ := exists_lt_of_csInf_lt (show {r | 0 ≤ r ∧ P r}.Nonempty from h.witness) hs
  exact h.mono le.le ht.2

omit h in
theorem bound (hs : 0 ≤ s) (hp : ∀ u, s < u → P u) : threshold P ≤ s := by
  by_contra! hlt
  obtain ⟨u,hu,hu'⟩ := exists_between hlt
  exact (not_le_of_gt hu') (le (hs.trans hu.le) (hp u hu))

theorem entails (imp : ∀ s, 0 ≤ s → P s → Q s) : threshold Q ≤ threshold P := by
  refine le_csInf h.witness fun r hr => ?_
  exact le hr.1 (imp r hr.1 hr.2)

theorem zero (hp : P 0) : threshold P = 0 := (le le_rfl hp).antisymm h.nonneg

end Height

end QINilpotent.PaperI.Loops
