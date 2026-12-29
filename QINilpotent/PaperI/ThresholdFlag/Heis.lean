module

public import QINilpotent.PaperI.ThresholdFlag.Three
public import QINilpotent.PaperI.ThresholdFlag.Cuts

/-! Canonical three-step flag for the Heisenberg examples. -/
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
    {S : Action G E} 
namespace Heis
open Step
variable (e : ExpChart G L) (S : Action G E) (X Y Z : L)
    (central : ∀ g (t : ℝ), Commute g (e.exp (t • Z)))
    (commutator : ∀ g h : G, ∃ t : ℝ, g*h*g⁻¹*h⁻¹ = e.exp (t • Z))
    (spans : ∀ g, ∃ r s t : ℝ, g = e.exp (r • Z) * e.exp (s • X) * e.exp (t • Y))

include central in
theorem first : Central e S (Space.whole S) Z := by
  intro g t x _
  rw [← S.mul,← S.mul,(central g t).eq]

include commutator in
theorem later {M : Space S} (le : M.W ≤ (nextSpace (first e S Z central)).W) :
    Central e S M X := by
  intro g t x hx
  let h := e.exp (t • X)
  obtain ⟨r,hr⟩ := commutator h g
  have he := (mem (first e S Z central)).mp (le (M.stable g _ (M.stable h _ hx)))
  have hh := he.2 r
  rw [← hr,S.mul,S.mul,S.mul,S.inv_apply,S.inv_apply] at hh
  exact hh.symm

variable [CompleteSpace E]

noncomputable def flag : Flag e S (Fin 3) :=
  three (first e S Z central) (later e S X Z central commutator le_rfl)
    (later e S Y Z central commutator (Step.sub _)) spans

variable {x : E}

theorem mem_zero :
    x ∈ ((flag e S X Y Z central commutator spans).M 0).W ↔
      ∀ y, Fixed e S Z y → ⟪y,x⟫ = 0 := by
  change x ∈ (piece (first e S Z central)).W ↔ _
  constructor
  · intro hx y hy
    exact (Submodule.mem_orthogonal _ _).mp hx.2 _ ⟨Submodule.mem_top,hy⟩
  exact fun h => ⟨Submodule.mem_top,(Submodule.mem_orthogonal _ _).mpr fun y hy => h _ hy.2⟩

theorem mem_one :
    x ∈ ((flag e S X Y Z central commutator spans).M 1).W ↔
      Fixed e S Z x ∧ ∀ y, Fixed e S Z y → Fixed e S X y → ⟪y,x⟫ = 0 := by
  change x ∈ (piece (later e S X Z central commutator le_rfl)).W ↔ _
  constructor
  · intro hx
    exact ⟨hx.1.2,fun y hz hy =>
      (Submodule.mem_orthogonal _ _).mp hx.2 _ ⟨⟨Submodule.mem_top,hz⟩,hy⟩⟩
  exact fun h => ⟨⟨Submodule.mem_top,h.1⟩,
    (Submodule.mem_orthogonal _ _).mpr fun y hy => h.2 _ hy.1.2 hy.2⟩

theorem mem_two :
    x ∈ ((flag e S X Y Z central commutator spans).M 2).W ↔
      Fixed e S Z x ∧ Fixed e S X x ∧ x ∈ (Space.fixed S ⊤).Wᗮ := by
  let hX := later e S X Z central commutator le_rfl
  let hY := later e S Y Z central commutator (Step.sub hX)
  change x ∈ (piece hY).W ↔ _
  rw [← last (first e S Z central) hX hY spans]
  exact ⟨fun h => ⟨h.1.1.2,h.1.2,h.2⟩,fun h => ⟨⟨⟨Submodule.mem_top,h.1⟩,h.2.1⟩,h.2.2⟩⟩

end Heis

end Threshold

end QINilpotent.PaperI
