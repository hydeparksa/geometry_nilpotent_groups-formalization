module

public import QINilpotent.PaperI.UpperFactors.Laplace

/-! The drift shears the clock by the brackets of the active letters with the passive short letter. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace
open Traces

variable {ι κ Λ V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype ι]
    {c : ℕ} (F : Geometry.Free.Model V c) (v : Basis (Axis ι κ Λ) ℝ V)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {δ q : ℝ} (B : IntegralList ι κ Λ δ q)
local notation "∂₀" => letter F.H v

noncomputable def shear (v : Basis (Axis ι κ Λ) ℝ V) : Geometry.Free.Drift V (Axis ι κ Λ) ι :=
  ⟨v,.clock,fun j => .space (some j),fun _ => .space none,by simp,by simp⟩

theorem IntegralList.weight (j : ι) :
    B.T.weight (shear v).y = B.T.weight ((shear v).i j) + B.T.weight ((shear v).j j) := by
  simp only [shear,B.short,B.T.temporal _ B.clock,mul_two]

theorem IntegralList.squares (u : Family F.e μ) :
    Heat.laplaceField F.H.central.smooth (F.i ∘ (shear v).b) u B.T.space =
      ∑ j : ι, ∂₀ (.space (some j)) (∂₀ (.space (some j)) u) := by
  simp only [B.space,spatialAxes,Heat.laplaceField,Finset.sum_map,Function.Embedding.coeFn_mk,
    Function.comp_apply,pow_two,mul_apply_eq_comp]
  rfl

theorem IntegralList.remaining {j : Axis ι κ Λ} (h : j ∉ B.T.space) :
    ∀ l, j ≠ .space (some l) := by
  intro l he
  rw [B.space] at h
  exact h (Finset.mem_map.mpr ⟨l,Finset.mem_univ _,he.symm⟩)

end QINilpotent.PaperI.Upper
