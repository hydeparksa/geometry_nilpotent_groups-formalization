module

public import QINilpotent.PaperI.CostQuotient.Space

/-! Pointwise translations induce an action of the entire product group on classes of families. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : Type*} [Group G] {S : Action G (Hilbert μ)}
    (T : Spatial S) {h a : ℝ} {x y : ℝ → Hilbert μ} {g : ℝ → G}

namespace Spatial
include T

theorem translate_moments (g : ℝ → G) (x : ℝ → Hilbert μ) :
    moments (translate S g x) = moments x := by
  funext r p
  exact T.size_eq _ _ _

theorem translate_budget (g : ℝ → G) (x : ℝ → Hilbert μ) (hx : x ∈ budget μ h) :
    translate S g x ∈ budget μ h := by
  refine ⟨fun r => T.all _ (hx.1 r),?_⟩
  rw [T.translate_moments]
  exact hx.2

noncomputable def onBudget (T : Spatial S) (h : ℝ) (g : ℝ → G) :
    Module.End ℝ (budget μ h) :=
  (translate S g).restrict (T.translate_budget g)

theorem shift_negligible (h : ℝ) (g : ℝ → G) :
    negligible μ h ≤ (negligible μ h).comap (T.onBudget h g) := by
  intro x hx
  change Below h (moments (translate S g x.val))
  rw [T.translate_moments]
  exact hx

noncomputable def onPower (T : Spatial S) (h : ℝ) : (ℝ → G) →* Module.End ℝ (AtPower μ h) where
  toFun g := (negligible μ h).mapQ (negligible μ h) (T.onBudget h g) (T.shift_negligible h g)
  map_one' := by
    apply LinearMap.ext
    intro x
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      rw [Submodule.mapQ_apply,one_apply_eq_self]
      apply congrArg Submodule.Quotient.mk
      exact Subtype.ext (funext fun r => S.one _)
  map_mul' g k := by
    apply LinearMap.ext
    intro x
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      rw [mul_apply_eq_comp,Submodule.mapQ_apply,Submodule.mapQ_apply,Submodule.mapQ_apply]
      apply congrArg Submodule.Quotient.mk
      exact Subtype.ext (funext fun r => S.mul _ _ _)

end Spatial

end QINilpotent.PaperI.Scaling
