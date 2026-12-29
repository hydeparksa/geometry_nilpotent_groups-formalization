module

public import QINilpotent.PaperI.CutPrimitive.Unique

/-! Common cuts in integrated form, with uniqueness and strong convergence. -/
@[expose] public section
namespace QINilpotent.PaperI.Cuts
open Module Set
open Filter Topology
open scoped RealInnerProductSpace

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Action G E}
variable [CompleteSpace E]
variable [TopologicalSpace G] [SecondCountableTopology G] [Group.IsNilpotent G]

theorem common_cocycles (S : Action G E) (hS : ∀ x : E, Continuous fun g => S.T g x) :
    ∃ C : ℕ → Space S,
      (∀ j, (C j).W ≤ (Space.fixed S ⊤).Wᗮ) ∧
      (∀ x, Tendsto (fun j => (C j).P x) atTop (𝓝 (x - (Space.fixed S ⊤).P x))) ∧
      ∀ j (V : Type*) [AddCommGroup V] [Module ℝ V]
        (ρ : G →* Module.End ℝ V), Twist.Unipotent ρ →
        ∀ c : G → V →ₗ[ℝ] E, Twist.Cocycle S ρ c →
          ∃! p : V →ₗ[ℝ] E, (∀ v, (C j).P (p v) = p v) ∧
            ∀ g v, Twist.δ S ρ p g v = (C j).P (c g v) := by
  refine ⟨fun i => (Tower.R S i).perp, fun i => Submodule.orthogonal_le (Tower.fixed_le S i),
    Tower.strong_cut S hS, ?_⟩
  intro i V _ _ ρ hu c hc
  let M := (Tower.R S i).perp
  obtain ⟨p,hp,he⟩ := Twist.on_cut hu hc i
  refine ⟨p,⟨fun v => M.eq (hp v),he⟩,?_⟩
  intro q hq
  have hm : M.W ≤ (Space.fixed S ⊤).Wᗮ := Submodule.orthogonal_le (Tower.fixed_le S i)
  exact Twist.primitive_unique hu hm q p
    (fun v => hq.1 v ▸ M.mem (q v)) hp
    (fun g => LinearMap.ext fun v => (hq.2 g v).trans (he g v).symm)

end QINilpotent.PaperI.Cuts
