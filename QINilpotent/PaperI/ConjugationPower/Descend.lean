module

public import QINilpotent.PaperI.ConjugationPower.Output

/-! Strict power gains in every positive degree, by descending induction. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {G : Type*} [Group G] {D : Subgroup G} {w : G → ℝ≥0∞ → ℝ}
variable [TopologicalSpace G] [IsTopologicalGroup G] {L : Type*}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    (C : CentralFiltration e c)
    {U : Submodule ℝ L}  {A q : ℝ} {b : ℕ}
variable {k : ℕ} {Y : ℕ → L} {v : ℕ → ℝ → ℝ≥0∞ → ℝ}
variable (H : Comparison e D U w k Y v)
variable (hb : b < k) (hA : 0 < A) (cheap : ∀ i ∈ (Finset.range k).erase b, Cheaper e w Y v b A i)
variable [FiniteDimensional ℝ L]

include C H

theorem Comparison.step (hb : b < k) (pos : 0 < b)
    (ih : ∀ j, b < j → j < k → Gains e w Y v j) : Gains e w Y v b := by
  obtain ⟨B,K,hK,test⟩ := H.estimate
  obtain ⟨A,hA,hB,cheap⟩ := H.choose_length ih B
  have hp : 0 < (b : ℝ) := by exact_mod_cast pos
  obtain ⟨h₁,h₂⟩ := compare_gains (g := v b) hA hp (H.little b hb) (fun q hq =>
    (H.principal C hb hA cheap q).trans (output_close hA cheap hK (test b hb) hB hq))
  exact ⟨H.length.gain H.matched (H.mem b hb) (H.raw b hb) h₁,h₂⟩

theorem Comparison.gains (b : ℕ) (hb : b < k) (pos : 0 < b) : Gains e w Y v b := by
  suffices hh : ∀ n : ℕ, ∀ b : ℕ, k ≤ n+b → b < k → 0 < b → Gains e w Y v b from
    hh k b (by omega) hb pos
  intro n
  induction n with
  | zero => intro i hi h; omega
  | succ n ih =>
    intro i hi hk hp
    exact H.step C hk hp (fun j hj hj' => ih _ (by omega) hj' (by omega))

end QINilpotent.PaperI.Scaling
