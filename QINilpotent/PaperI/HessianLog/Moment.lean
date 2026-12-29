module

public import QINilpotent.PaperI.HessianLog.Rebase

/-! The derivative of the comparison at a random base point, along any fresh path with a prescribed velocity. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open LieSubmodule

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)
    {U : Type*} [AddCommGroup U] [Module ℝ U]
    {N : Submodule ℝ M} {p : M →ₗ[ℝ] U} {q : Dual ℝ M} {B : U →ₗ[ℝ] Dual ℝ U}
    (h : LayerPair d N p q B)
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a Y : M} {b Z : Ω → M} {z : ℝ → Ω → M}
    (ha : a ∈ N) (hb : HasMoments μ b ∧ ∀ᵐ ω ∂μ, b ω ∈ N)
    (hY : Y ∈ N) (hz : Rate μ z (fun _ => 0) Z)
    (hzN : ∀ t, ∀ᵐ ω ∂μ, z t ω ∈ N)

include Q in
theorem comparison_moments (A : M →ₗ[ℝ] M) (a : M) {b : Ω → M} (h : HasMoments μ b) :
    HasMoments μ (fun ω => comparison d A a (b ω)) :=
  ((HasMoments.const a).pair h).poly (comparison_poly Q A)

include h Q ha hb hY hz hzN in
theorem comparison_rate (s : U →ₗ[ℝ] M) :
    Rate μ (fun t ω => comparison d (s.comp p) (d.product (a,t • Y)) (d.product (b ω,z t ω)))
      (fun ω => comparison d (s.comp p) a (b ω))
      (fun ω => tangent d (comparison d (s.comp p) a (b ω)) (s (p (b ω-a))) Y (Z ω)
        (s (p (Z ω-Y)))) := by
  have x := (hb.1.sub (.const a)).linear (s.comp p)
  apply (step_rate Q (s.comp p) (comparison_moments Q _ a hb.1) x Y hz).congr
    _ (ae_eq_refl _) (ae_eq_refl _)
  intro t
  filter_upwards [hb.2,hzN t] with ω hb' hz'
  exact (log_step D h ha hb' (N.smul_mem t hY) hz' s).symm

end QINilpotent.PaperI.Powers
