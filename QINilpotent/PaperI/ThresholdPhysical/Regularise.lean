module

public import QINilpotent.PaperI.ThresholdPhysical.Theorem
public import QINilpotent.PaperI.ThresholdEnvelope.Geodesic
public import QINilpotent.PaperI.ThresholdFlag.Theorem
public import QINilpotent.PaperI.WordFirst.Abelian

/-! Regularisation of arbitrary positive increasing bounds, applied to the actual ordinary first error. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


namespace Threshold
open Cuts Mark Scaling
open scoped RealInnerProductSpace Pointwise ENNReal
universe u

variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G H M : Type*} [Group G] [MetricSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)} {F : Cocycle μ G d}
    [IsTopologicalGroup H] {m : ℕ} (D : CentralFiltration d m)
    [IsTopologicalGroup G] {c : ℕ} (C : CentralFiltration e c)
    {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (O : Ordinary d V Z)
    {w : ℝ → ℝ} (hw : Envelope w)
variable [FiniteDimensional ℝ L] [IsIsometricSMul G G]

omit [FiniteDimensional ℝ L] [IsIsometricSMul G G] [FiniteDimensional ℝ V]
    [IsTopologicalGroup G] in
theorem error_zero : lpNorm (error O e F θ 1) 2 μ = 0 := by
  have he : error O e F θ 1 =ᵐ[μ] 0 := by
    filter_upwards [F.one] with ω h
    have h₀ : e.exp.symm 1 = 0 := e.exp.symm_apply_eq.mpr e.zero.symm
    simp [error,h,h₀]
  rw [lp_ae _ he,lpNorm_zero]

variable (h : F.Marked e S θ)
include D h

omit [FiniteDimensional ℝ L] [IsIsometricSMul G G] [FiniteDimensional ℝ V]
    [IsTopologicalGroup G] in
theorem error_add (g k : G) : error O e F θ (g*k) =ᵐ[μ]
    error O e F θ g + (fun ω => error O e F θ k (F.shift g ω)) := by
  obtain ⟨Q⟩ := split_exists D
  have hh := congrArg O.p (h.velocity.mean_add Q h.acts h.strong g k)
  simp only [map_add,projected_first D O Q,LinearMap.comp_apply] at hh
  filter_upwards [F.rule g k] with ω he
  simp only [error,Pi.add_apply,he,Geometry.abelian_product D O.p O.kill,hh]
  abel

omit [FiniteDimensional ℝ L] [IsIsometricSMul G G] [FiniteDimensional ℝ V]
    [IsTopologicalGroup G] in
theorem error_subadd (g k : G) : lpNorm (error O e F θ (g*k)) 2 μ ≤
    lpNorm (error O e F θ g) 2 μ + lpNorm (error O e F θ k) 2 μ := by
  rw [lp_ae _ (error_add D O h g k)]
  apply (lpNorm_add_le (error_moments O g 2 (by simp)) (by norm_num)).trans
  rw [lp_shift 2 (error_moments O k) (F.mp g)]

include C in
theorem positive_minorant (u : Subdivision G) (hw : Increasing w) (bound : MetricBound O e F θ w) :
    Positive O e S θ (minorant w) h.strong := by
  obtain ⟨K,hK,k⟩ := bound
  exact positive D C O hw.regular h ⟨2*K,by positivity,
    regularised u hw (error_zero O) (error_subadd D O h) hK k⟩

end Threshold

end QINilpotent.PaperI
