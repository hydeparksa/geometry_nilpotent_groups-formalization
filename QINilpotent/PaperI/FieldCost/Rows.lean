module

public import QINilpotent.PaperI.FieldCost.Product

/-! A power modulo a subspace is tested by all rows vanishing on it. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : Type*} [AddCommGroup U] [Module ℝ U] {x y : ℝ → Ω → U} {a b h : ℝ}
    {M N : Submodule ℝ U} {σ : ℝ → Ω → Ω}

def ModCost (μ : Measure Ω) (a : ℝ) (M : Submodule ℝ U) (x : ℝ → Ω → U) :=
  ∀ l : Dual ℝ U, (∀ u ∈ M, l u = 0) → FieldCost μ a (fun r ω => l (x r ω))

abbrev RowCost (μ : Measure Ω) (a : ℝ) (x : ℝ → Ω → U) := ModCost μ a ⊥ x

theorem RowCost.row (h : RowCost μ a x) (l : Dual ℝ U) :
    FieldCost μ a (fun r ω => l (x r ω)) := h l (by simp)

namespace ModCost

theorem raise (hx : ModCost μ a M x) (hab : a ≤ b) : ModCost μ b M x :=
  fun l hl => (hx l hl).raise hab

theorem mono (hx : ModCost μ a M x) (le : M ≤ N) : ModCost μ a N x :=
  fun l hl => hx l (fun u hu => hl u (le hu))

theorem congr (hx : ModCost μ a M x) (eq : ∀ r, x r =ᵐ[μ] y r) : ModCost μ a M y :=
  fun l hl => (hx l hl).congr fun r => (eq r).mono fun _ he => congrArg l he

theorem add (hx : ModCost μ a M x) (hy : ModCost μ a M y) :
    ModCost μ a M (fun r ω => x r ω + y r ω) := by
  intro l hl
  simp only [map_add]
  exact (hx l hl).add (hy l hl)

theorem neg (hx : ModCost μ a M x) : ModCost μ a M (fun r ω => -x r ω) := by
  intro l hl
  simp only [map_neg]
  exact (hx l hl).neg

theorem scale (hx : ModCost μ a M x) (t : ℝ) :
    ModCost μ a M (fun r ω => t • x r ω) := by
  intro l hl
  simp only [map_smul,smul_eq_mul]
  exact (hx l hl).scale t

theorem shift (hx : ModCost μ a M x) (hσ : ∀ r, MeasurePreserving (σ r) μ μ) :
    ModCost μ a M (fun r ω => x r (σ r ω)) :=
  fun l hl => (hx l hl).shift hσ

theorem within (hx : ∀ r ω, x r ω ∈ M) : ModCost μ a M x := by
  intro l hl
  simp only [show ∀ r ω, l (x r ω) = 0 from fun r ω => hl _ (hx r ω)]
  exact FieldCost.zero

end ModCost

end QINilpotent.PaperI.Scaling
