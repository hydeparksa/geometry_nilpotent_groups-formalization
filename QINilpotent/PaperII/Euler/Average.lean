module

public import QINilpotent.PaperII.Euler.Exterior

/-! Averaging a finite-dimensional representation. We integrate
scalar matrix coefficients. This avoids any choice of norm on the
exterior, cycle or homology spaces. -/
@[expose] public section
namespace QINilpotent.PaperII.Euler
open Module Filter Topology Set Metric Forms Homology MeasureTheory Measure
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {C E F : Type*} [Group C] [TopologicalSpace C]
    [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

structure CompactAction (C E : Type*) [Group C] [TopologicalSpace C]
    [AddCommMonoid E] [Module ℝ E] where
  act : C →* Module.End ℝ E
  cont : ∀ (x : E) (f : Dual ℝ E), Continuous (fun k => f (act k x))

namespace CompactAction

variable (ρ : CompactAction C E)

def fixed : Submodule ℝ E where
  carrier := {x | ∀ k, ρ.act k x = x}
  zero_mem' := fun k => map_zero _
  add_mem' := fun {_ _} a b k => by rw [map_add,a k,b k]
  smul_mem' := fun t _ a k => by rw [map_smul,a k]

variable [MeasurableSpace C] [BorelSpace C] [CompactSpace C]
    (μ : Measure C) [IsProbabilityMeasure μ]

theorem integrable (x : E) (f : Dual ℝ E) :
    Integrable (fun k => f (ρ.act k x)) μ :=
  (ρ.cont x f).integrable_of_hasCompactSupport (.of_compactSpace _)

noncomputable def barycentre : E →ₗ[ℝ] Dual ℝ (Dual ℝ E) where
  toFun x := {
    toFun f := ∫ k, f (ρ.act k x) ∂μ
    map_add' f g := integral_add (ρ.integrable μ x f) (ρ.integrable μ x g)
    map_smul' t f := integral_smul t (fun k => f (ρ.act k x)) }
  map_add' x y := by
    apply LinearMap.ext
    intro f
    change (∫ k, f (ρ.act k (x+y)) ∂μ) = (∫ k, f (ρ.act k x) ∂μ) + ∫ k, f (ρ.act k y) ∂μ
    simp only [map_add]
    exact integral_add (ρ.integrable μ x f) (ρ.integrable μ y f)
  map_smul' t x := by
    apply LinearMap.ext
    intro f
    change (∫ k, f (ρ.act k (t • x)) ∂μ) = t • ∫ k, f (ρ.act k x) ∂μ
    simp only [map_smul]
    exact integral_smul t _

variable [Module.Finite ℝ E]

theorem average_exists : ∃ P : E →ₗ[ℝ] E, ∀ x (f : Dual ℝ E),
    f (P x) = ∫ k, f (ρ.act k x) ∂μ := by
  let _ : AddCommGroup E := Module.addCommMonoidToAddCommGroup ℝ
  refine ⟨(Module.evalEquiv ℝ E).symm.toLinearMap.comp (ρ.barycentre μ),fun x f => ?_⟩
  exact LinearMap.congr_fun ((Module.evalEquiv ℝ E).apply_symm_apply (ρ.barycentre μ x)) f

noncomputable def average : E →ₗ[ℝ] E := (ρ.average_exists μ).choose

theorem scalar (x : E) (f : Dual ℝ E) : f (ρ.average μ x) = ∫ k, f (ρ.act k x) ∂μ :=
  (ρ.average_exists μ).choose_spec x f

end CompactAction

end QINilpotent.PaperII.Euler
