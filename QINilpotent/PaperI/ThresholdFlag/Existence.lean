module

public import QINilpotent.PaperI.ThresholdFlag.Stage

/-! A basis of each central stage suffices, even if some resulting summands vanish. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


namespace Threshold
open Cuts Mark
open scoped RealInnerProductSpace
universe u

variable {G : Type*} [Group G] [TopologicalSpace G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} {Y : L}
namespace Step
variable {M : Space S} {x : E}
variable [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    {c : ℕ} (C : CentralFiltration e c) {k : ℕ}
variable [CompleteSpace E]

omit [CompleteSpace E] in
theorem generate (triv : Trivial C M (k+1)) {ι : Type*} [Fintype ι]
    (b : Basis ι ℝ (C.stage k)) (basis : ∀ i x, x ∈ M.W → Fixed e S (b i).val x) :
    Trivial C M k := by
  intro a ha x hx
  let v : C.stage k := ⟨a,ha⟩
  let y (i) := (b.repr v i) • b i
  have hh (s : Finset ι) : S.T (e.exp ((∑ i ∈ s, y i : C.stage k).val)) x = x := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [e.zero]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi,Submodule.coe_add,add_comm,← left C triv _ (y i).property hx]
      have h : S.T (e.exp (y i).val) x = x := basis i x hx _
      rw [h,ih]
  have he := hh Finset.univ
  simp only [y,b.sum_repr] at he
  exact he

theorem over_list {ι : Type*} (B : ι → C.stage k) (s : Finset ι)
    (triv : Trivial C M (k+1)) (fixed : (Space.fixed S ⊤).W ≤ M.W)
    (done : ∀ N : Space S, N.W ≤ M.W → (Space.fixed S ⊤).W ≤ N.W → Trivial C N (k+1) →
      (∀ i ∈ s, ∀ x ∈ N.W, Fixed e S (B i).val x) → Finishes e N) :
    Finishes e M := by
  classical
  induction s using Finset.induction_on generalizing M with
  | empty => exact done M le_rfl fixed triv (by simp)
  | insert i s _ ih =>
    let h := isCentral C triv (B i).property
    apply prepend h
    have le : (Space.fixed S ⊤).W ≤ (nextSpace h).W :=
      fun x hx => ⟨fixed hx,fun t => (Space.mem_fixed _ _).mp hx _ (Subgroup.mem_top _)⟩
    have tr : Trivial C (nextSpace h) (k+1) := fun a ha x hx => triv a ha x (sub h hx)
    apply ih tr le
    intro N hN hn tr' basis
    apply done N (hN.trans (sub h)) hn tr'
    intro j hj x hx
    rcases Finset.mem_insert.mp hj with rfl|hs
    · exact ((mem h).mp (hN hx)).2
    exact basis _ hs _ hx

end Step

end Threshold

end QINilpotent.PaperI
