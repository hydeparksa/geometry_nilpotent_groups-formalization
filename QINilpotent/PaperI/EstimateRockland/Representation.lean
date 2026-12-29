module

public import QINilpotent.PaperI.EstimateRockland.Skew
public import QINilpotent.PaperII.Weak.Chart
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Continuous unitary representations and their fixed vectors. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Continuity is in the strong operator topology. -/
structure Unitary (G E : Type*) [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  act : G → E ≃ₗᵢ[ℂ] E
  one : ∀ x, act 1 x = x
  mul : ∀ g h x, act (g*h) x = act g (act h x)
  continuous : ∀ x, Continuous (fun g => act g x)

namespace Unitary
variable (π : Unitary G E)

def Irreducible : Prop :=
  ∀ W : Submodule ℂ E, IsClosed (W : Set E) → (∀ g x, x ∈ W → π.act g x ∈ W) →
    W = ⊥ ∨ W = ⊤

def NontrivialAction : Prop := ∃ g x, π.act g x ≠ x

def fixed : Submodule ℂ E where
  carrier := {x | ∀ g, π.act g x = x}
  zero_mem' := fun _ => map_zero _
  add_mem' := fun {x y} h k g => by rw [map_add,h g,k g]
  smul_mem' := fun c x h g => by rw [map_smul,h g]

theorem fixed_closed : IsClosed (π.fixed : Set E) := by
  change IsClosed {x | ∀ g, π.act g x = x}
  rw [ofPred_forall]
  exact isClosed_iInter fun g => isClosed_eq (π.act g).continuous continuous_id

theorem fixed_zero (hi : π.Irreducible) (hn : π.NontrivialAction)
    {x : E} (h : ∀ g, π.act g x = x) : x = 0 := by
  have inv (g : G) (y : E) (hy : y ∈ π.fixed) : π.act g y ∈ π.fixed := by
    rwa [show π.act g y = y from hy g]
  rcases hi _ π.fixed_closed inv with eq|eq
  · have hx : x ∈ π.fixed := h
    exact (Submodule.mem_bot ℂ).mp (eq ▸ hx)
  · obtain ⟨g,y,hy⟩ := hn
    have hh : y ∈ π.fixed := by rw [eq]; exact Submodule.mem_top
    exact (hy (hh g)).elim

def stabiliser (x : E) : Subgroup G where
  carrier := {g | π.act g x = x}
  one_mem' := π.one _
  mul_mem' {g h} hg hh := by
    change π.act g x = x at hg
    change π.act h x = x at hh
    change π.act (g*h) x = x
    rw [π.mul,hh,hg]
  inv_mem' {g} hg := by
    change π.act g x = x at hg
    change π.act g⁻¹ x = x
    apply (π.act g).injective
    rw [← π.mul,mul_inv_cancel,π.one,hg]

end Unitary

end QINilpotent.PaperI.Estimates
