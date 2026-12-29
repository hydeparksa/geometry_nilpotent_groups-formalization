module

public import QINilpotent.PaperI.ChoiceDetection.Visit

/-! Monotone sequences cofinal in an exhaustion converge strongly. -/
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
variable [IsTopologicalGroup G]
namespace Exhaustion
variable (A : Exhaustion e S) {i j : ℕ}
variable {P : ℕ → Space S}

theorem closer (le : M.W ≤ N.W) (hn : Admissible e N) (x : E) :
    ‖N.P x - (x - (Space.fixed S ⊤).P x)‖ ≤ ‖M.P x - (x - (Space.fixed S ⊤).P x)‖ := by
  have b := Threshold.proj_norm N.perp (M.P x - (x - (Space.fixed S ⊤).P x))
  rw [N.proj_perp,map_sub,map_sub,N.eq (le (M.mem x)),
    N.kill (flip hn.free ((Space.fixed S ⊤).mem x)),sub_zero] at b
  convert b using 2
  abel

theorem cofinal (adm : ∀ j, Admissible e (P j)) (mono : Monotone fun j => (P j).W)
    (cof : ∀ i, ∃ j, (A.Q i).W ≤ (P j).W) : Common e P := by
  refine ⟨adm,fun x => Metric.tendsto_atTop.mpr ?_⟩
  intro ε he
  obtain ⟨i,hi⟩ := (Metric.tendsto_atTop.mp (A.common.strong x) ε he)
  obtain ⟨j,hj⟩ := cof i
  refine ⟨j,fun k hk => ?_⟩
  rw [dist_eq_norm]
  exact (closer (hj.trans (mono hk)) (adm k) x).trans_lt (by
    rw [← dist_eq_norm]; exact hi i le_rfl)

theorem sequence (r : ℕ → ℕ → Space S) (t : ∀ i j, A.After j (r i j)) :
    ∃ s : ℕ → ℕ, (∀ n, n ≤ s n) ∧ StrictMono s ∧
      ∀ n, (r n (s n)).W ≤ (A.Q (s (n+1))).W := by
  choose k h using fun i j => (t i j).2
  let s : ℕ → ℕ := Nat.rec 0 (fun i j => max (j+1) (k i j))
  have hs : StrictMono s := strictMono_nat_of_lt_succ fun i => le_max_left (s i + 1) (k i (s i))
  refine ⟨s,hs.id_le,hs,fun i => (h i (s i)).trans (A.mono ?_)⟩
  exact le_max_right (s i + 1) (k i (s i))

end Exhaustion

end QINilpotent.PaperI.Choices
