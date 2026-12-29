module

public import QINilpotent.PaperII.Euler.Average

/-! The Haar projection and the trace of the fixed subspace. -/
@[expose] public section
namespace QINilpotent.PaperII.Euler
open Module Filter Topology Set Metric Forms Homology MeasureTheory Measure
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {C E F : Type*} [Group C] [TopologicalSpace C]
    [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
    [MeasurableSpace C] [BorelSpace C] [IsTopologicalGroup C] [CompactSpace C]
    (μ : Measure C) [IsHaarMeasure μ] [IsProbabilityMeasure μ]
    [Module.Finite ℝ E] [Module.Finite ℝ F]

theorem dual_separates {x y : E} (h : ∀ f : Dual ℝ E, f x = f y) : x = y := by
  let _ : AddCommGroup E := Module.addCommMonoidToAddCommGroup ℝ
  exact (Module.evalEquiv ℝ E).injective (LinearMap.ext h)

namespace CompactAction

variable (ρ : CompactAction C E)

omit [IsTopologicalGroup C] [μ.IsHaarMeasure] in
theorem linear_constant (f : E →ₗ[ℝ] F) {x : E} (h : ∀ k, f (ρ.act k x) = f x) :
    f (ρ.average μ x) = f x := by
  apply dual_separates
  intro g
  rw [← LinearMap.comp_apply,ρ.scalar]
  simp [h]

theorem average_mem (x : E) : ρ.average μ x ∈ ρ.fixed := by
  intro k
  apply dual_separates
  intro f
  rw [← LinearMap.comp_apply,ρ.scalar,ρ.scalar]
  simpa only [map_mul,mul_apply_eq_comp,LinearMap.comp_apply] using
    integral_mul_left_eq_self (μ:=μ) (fun l => f (ρ.act l x)) k

omit [IsTopologicalGroup C] [μ.IsHaarMeasure] in
theorem average_fixed {x : E} (h : x ∈ ρ.fixed) : ρ.average μ x = x :=
  ρ.linear_constant μ LinearMap.id h

theorem projection : LinearMap.IsProj ρ.fixed (ρ.average μ) :=
  ⟨ρ.average_mem μ, fun _ => ρ.average_fixed μ⟩

omit [IsTopologicalGroup C] [μ.IsHaarMeasure] in
theorem trace_integrable : Integrable (fun k => LinearMap.trace ℝ E (ρ.act k)) μ := by
  let _ : AddCommGroup E := Module.addCommMonoidToAddCommGroup ℝ
  let b := Module.finBasis ℝ E
  simp only [LinearMap.trace_eq_matrix_trace ℝ b,Matrix.trace,Matrix.diag_apply,
    LinearMap.toMatrix_apply]
  exact integrable_finsetSum _ fun i _ => ρ.integrable μ (b i) (b.coord i)

theorem trace : (∫ k, LinearMap.trace ℝ E (ρ.act k) ∂μ) = (finrank ℝ ρ.fixed : ℝ) := by
  let _ : AddCommGroup E := Module.addCommMonoidToAddCommGroup ℝ
  let b := Module.finBasis ℝ E
  rw [← (ρ.projection μ).trace]
  simp only [LinearMap.trace_eq_matrix_trace ℝ b,Matrix.trace,Matrix.diag_apply,
    LinearMap.toMatrix_apply]
  refine (integral_finsetSum Finset.univ (fun i _ => ρ.integrable μ (b i) (b.coord i))).trans ?_
  exact Finset.sum_congr rfl fun i _ => (ρ.scalar μ (b i) (b.coord i)).symm

end CompactAction

end QINilpotent.PaperII.Euler
