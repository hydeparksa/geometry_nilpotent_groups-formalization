module

public import QINilpotent.PaperI.CutSpaces.Block

/-! A decreasing sequence of residual spaces using a countable dense family in each central layer. -/
@[expose] public section
namespace QINilpotent.PaperI.Cuts
open Module Set
open Filter Topology
open scoped RealInnerProductSpace

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Action G E}
variable [CompleteSpace E]
variable [TopologicalSpace G] [SecondCountableTopology G]
namespace Tower
open TopologicalSpace Subgroup
variable (S : Action G E)

abbrev Tests := ℕ × ℕ × ℕ

noncomputable def test (i : ℕ) : Tests :=
  (Nat.unpair i |>.1, Nat.unpair (Nat.unpair i).2)

theorem onto (n a b : ℕ) : ∃ i, test i = (n,a,b) :=
  ⟨Nat.pair n (Nat.pair a b), by simp [test]⟩

noncomputable def point (G : Type*) [Group G] [TopologicalSpace G] [SecondCountableTopology G]
    (t : Tests) : G := denseSeq (upperCentralSeries G (t.1+1) : Set G) t.2.1

noncomputable def tol (t : Tests) : ℝ := 1 / ((t.2.2 : ℝ) + 1)

theorem chooseBlock (R : Space S) (t : Tests) :
    ∃ B : Space S, B.W ≤ R.W ∧ Block B (point G t) ∧
      ∀ x ∈ R.W, x ∈ (Space.fixed S (upperCentralSeries G t.1)).W →
      x ∈ B.Wᗮ → ⟪x,x - S.T (point G t) x⟫ ≤ ‖x‖ ^ 2 * tol t := by
  let M := R.meet (Space.fixed S (upperCentralSeries G t.1))
  have hz : point G t ∈ upperCentralSeries G (t.1+1) :=
    (denseSeq (upperCentralSeries G (t.1+1) : Set G) t.2.1).property
  obtain ⟨B,hb,hu,ha⟩ := M.extract hz (fun _ hx => hx.2)
    (show 0 < tol t by unfold tol; positivity)
  exact ⟨B,fun _ hx => (hb hx).1,hu,fun x hx he => ha x ⟨hx,he⟩⟩

noncomputable def pick (R : Space S) (t : Tests) : Space S :=
  (chooseBlock S R t).choose

noncomputable def R : ℕ → Space S
  | 0 => Space.whole S
  | i+1 => (R i).meet (pick S (R i) (test i)).perp

noncomputable def slice (i : ℕ) : Space S := pick S (R S i) (test i)

theorem next (i : ℕ) : R S (i+1) = (R S i).meet (slice S i).perp := rfl

theorem anti : Antitone (fun i => (R S i).W) :=
  antitone_nat_of_succ_le fun _ _ hx => hx.1

theorem piece (i : ℕ) : (slice S i).W ≤ (R S i).W ∧ Block (slice S i) (point G (test i)) :=
  ⟨(chooseBlock S _ _).choose_spec.1,(chooseBlock S _ _).choose_spec.2.1⟩

theorem estimate (x : E) (h : ∀ i, x ∈ (R S i).W) (t : Tests)
    (hx : x ∈ (Space.fixed S (upperCentralSeries G t.1)).W) :
    ⟪x,x - S.T (point G t) x⟫ ≤ ‖x‖ ^ 2 * tol t := by
  obtain ⟨i,rfl⟩ := (show ∃ i, test i = t from onto t.1 t.2.1 t.2.2)
  exact (chooseBlock S _ _).choose_spec.2.2 _ (h i) hx (h (i+1)).2

end Tower

end QINilpotent.PaperI.Cuts
