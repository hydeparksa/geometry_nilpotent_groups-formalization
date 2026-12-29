module

public import QINilpotent.PaperI.ChoiceFlag.Separated

/-! An increasing subsequence of the standard flag cuts commutes with all equivariant projections. -/
@[expose] public section
namespace QINilpotent.PaperI.Choices
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {G : Type*} [Group G] {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} [CompleteSpace E] {M N : Space S} {x y : E}
variable [TopologicalSpace G] {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {Y : L} {hS : S.Strong}
open Threshold Frequency Real
variable {ι : Type*} [Fintype ι] (F : Threshold.Flag e S ι) (natural : ∀ i, Universal (F.M i))
include natural

theorem universal_cut (hS : S.Strong) (j : ℕ) : Universal (F.cuts hS j) := by
  intro R x hx
  have he : (F.cuts hS j).P (R.P x) = R.P x := by
    conv => rhs; rw [← (F.cuts hS j).eq hx]
    rw [F.proj,F.proj,map_sum]
    exact Finset.sum_congr rfl fun i _ =>
      commute (universal_band (F.band hS j i) (natural i) R) x
  exact he ▸ (F.cuts hS j).mem _

theorem flag_inclusion (hS : S.Strong) {j k : ℕ}
    (lt : factor * radius j < sin 1 * radius k) :
    (F.cuts hS j).W ≤ (F.cuts hS k).W := by
  intro x hx
  rw [← (F.cuts hS j).eq hx,F.proj]
  exact Submodule.sum_mem _ (fun i _ => F.below hS k i
    (included (F.band hS j i) (F.band hS k i) (radius_pos j) (radius_pos k)
      lt (natural i) ((F.band hS j i).piece.mem x)))

theorem increasing (hS : S.Strong) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
    Monotone (fun j => (F.cuts hS (φ j)).W) := by
  have a (j : ℕ) : ∃ k : ℕ, j < k ∧ (F.cuts hS j).W ≤ (F.cuts hS k).W := by
    have h := radius_tendsto.const_mul_atTop gain
    obtain ⟨k,hk,hk'⟩ := ((eventually_gt_atTop j).and
      (h.eventually (eventually_gt_atTop (factor * radius j)))).exists
    exact ⟨k,hk,flag_inclusion F natural hS hk'⟩
  choose g h₁ h₂ using a
  let φ : ℕ → ℕ := Nat.rec 0 (fun _ x => g x)
  exact ⟨φ,strictMono_nat_of_lt_succ fun i => h₁ (φ i),
    monotone_nat_of_le_succ fun i => h₂ (φ i)⟩

end QINilpotent.PaperI.Choices
