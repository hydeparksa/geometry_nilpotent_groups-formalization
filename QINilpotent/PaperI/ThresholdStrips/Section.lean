module

public import QINilpotent.PaperI.ThresholdStrips.Deck

/-! Every point of the infinite cylinder has exactly one representative in the half-open fundamental domain. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure Filter Topology PaperII PaperII.Weak


namespace Threshold.Strips
open Cuts Mark Examples.Heis
open scoped ENNReal NNReal

namespace Roof
variable {A : Type} [MeasurableSpace A] {μ : Measure A} (D : Roof μ)

def cell : Set (A × ℝ) := {p | p.2 ∈ Ico 0 (D.r p.1)}

theorem cell_measurable : MeasurableSet D.cell :=
  (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (D.measurable.comp measurable_fst))

theorem crosses (p : A × ℝ) (n : ℤ) :
    (D.deck^n) p ∈ D.cell ↔ 0 ≤ ((D.deck^n) p).2 ∧ ((D.deck^(n+1)) p).2 < 0 := by
  rw [D.down,sub_neg]
  exact Iff.rfl

theorem maximal (p : A × ℝ) {n : ℤ} (h : (D.deck^n) p ∈ D.cell)
    (m : ℤ) (hm : 0 ≤ ((D.deck^m) p).2) : m ≤ n := by
  by_contra! hlt
  exact not_lt_of_ge hm ((D.decreasing p).antitone (show n+1 ≤ m by omega)
    |>.trans_lt ((D.crosses p n).mp h).2)

theorem one_crossing (p : A × ℝ) : ∃! n : ℤ, (D.deck^n) p ∈ D.cell := by
  have bdd : ∃ b : ℤ, ∀ n : ℤ, 0 ≤ ((D.deck^n) p).2 → n ≤ b := by
    refine ⟨max 0 ⌈p.2⌉,fun n h => ?_⟩
    rcases le_total n 0 with hn|hn
    · exact hn.trans (le_max_left _ _)
    have hh := D.leftward p hn
    simp at hh
    apply le_max_of_le_right
    suffices (n : ℝ) ≤ ⌈p.2⌉ by exact_mod_cast this
    linarith [Int.le_ceil p.2]
  have low : ∃ n : ℤ, 0 ≤ ((D.deck^n) p).2 := by
    let n := min 0 ⌊p.2⌋
    have hh := D.leftward p (show n ≤ 0 from min_le_left _ _)
    simp only [zpow_zero,Equiv.Perm.one_apply,Int.cast_zero,add_zero] at hh
    have hn : (n : ℝ) ≤ ⌊p.2⌋ := by exact_mod_cast (min_le_right 0 ⌊p.2⌋)
    exact ⟨n,by linarith [Int.floor_le p.2]⟩
  obtain ⟨n,hn,hi⟩ := Int.exists_greatest_of_bdd bdd low
  have hs : (D.deck^n) p ∈ D.cell := by
    refine (D.crosses p n).mpr ⟨hn,lt_of_not_ge fun h => ?_⟩
    have := hi (n+1) h
    omega
  exact ⟨n,hs,fun i h => le_antisymm (D.maximal p hs i ((D.crosses p i).mp h).1)
    (D.maximal p h n hn)⟩

noncomputable def index (p : A × ℝ) : ℤ := (D.one_crossing p).choose
noncomputable def rep (p : A × ℝ) : D.cell :=
  ⟨(D.deck^(D.index p)) p,(D.one_crossing p).choose_spec.1⟩

theorem rep_eq (p : A × ℝ) {n : ℤ} (hn : (D.deck^n) p ∈ D.cell) :
    (D.rep p).val = (D.deck^n) p := by
  have eq : n = D.index p := (D.one_crossing p).choose_spec.2 n hn
  rw [eq]
  rfl

theorem rep_self (p : D.cell) : D.rep p = p := by
  have hp : (D.deck^(0:ℤ)) p ∈ D.cell := by simp
  exact Subtype.ext ((D.rep_eq p hp).trans (by simp))

theorem rep_deck (p : A × ℝ) (n : ℤ) : D.rep ((D.deck^n) p) = D.rep p := by
  have eq : (D.deck^(D.index p - n)) ((D.deck^n) p) = (D.rep p).val := by
    rw [← Equiv.Perm.mul_apply,← zpow_add,sub_add_cancel]
    rfl
  exact Subtype.ext ((D.rep_eq _ (eq.symm ▸ (D.rep p).property)).trans eq)

end Roof

end Threshold.Strips

end QINilpotent.PaperI
