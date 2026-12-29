module

public import QINilpotent.PaperI.AreaProducts.Cubic

/-! Physical powers for products of increments on the two successive pieces of a split. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

variable {A B : ℝ → Hilbert μ} {u v w d : ℝ} {D E : ℝ → ℝ → Hilbert μ}
    {U : Flow μ} {x y z : Hilbert μ}

def UnitCost (A : ℝ → Hilbert μ) :=
  ∃ K : ℝ≥0∞ → ℝ, Allowance K ∧ ∀ t ∈ Icc (0:ℝ) 1, Bound K (A t)

def SplitCost (d : ℝ) (D : ℝ → ℝ → Hilbert μ) :=
  ∃ K : ℝ≥0∞ → ℝ, Allowance K ∧ ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → 1 ≤ s+t →
    Bound (fun p => K p*(s+t)^d) (D s t)

theorem ArmCost.left (h : ArmCost u A) : SplitCost u (fun s _ => A s) := by
  obtain ⟨K,hK,b⟩ := h
  exact ⟨K,hK,fun s t hs ht he => b _ he s ⟨hs,le_add_of_nonneg_right ht⟩⟩

theorem ArmCost.right (h : ArmCost u A) (U : Flow μ) :
    SplitCost u (fun s t => U.T s (A t)) := by
  obtain ⟨K,hK,b⟩ := h
  exact ⟨K,hK,fun s t hs ht he => U.bound s (b _ he t ⟨ht,le_add_of_nonneg_left hs⟩)⟩

namespace SplitCost

theorem raise (h : SplitCost u D) (hu : u ≤ d) : SplitCost d D := by
  obtain ⟨K,hK,b⟩ := h
  exact ⟨K,hK,fun s t hs ht he => (b s t hs ht he).mono fun p =>
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le he hu) (hK.nonneg p)⟩

theorem add (h : SplitCost d D) (j : SplitCost d E) :
    SplitCost d (fun s t => D s t + E s t) := by
  obtain ⟨K,hK,b⟩ := h
  obtain ⟨J,hJ,c⟩ := j
  exact ⟨_,hK.add hJ,fun s t hs ht he => ((b s t hs ht he).add (c s t hs ht he)).mono
    fun _ => by rw [add_mul]⟩

theorem product (h : SplitCost u D) (j : SplitCost v E) :
    SplitCost (u+v) (fun s t => product (D s t) (E s t)) := by
  obtain ⟨K,hK,b⟩ := h
  obtain ⟨J,hJ,c⟩ := j
  refine ⟨_,holder hK hJ,fun s t hs ht he =>
    ((b s t hs ht he).product (c s t hs ht he)).mono fun _ => le_of_eq ?_⟩
  rw [Real.rpow_add (by linarith : 0 < s+t)]
  ring

end SplitCost

end QINilpotent.PaperI.Areas
