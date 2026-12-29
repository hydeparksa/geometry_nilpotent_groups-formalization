module

public import QINilpotent.PaperI.ThresholdPhysical.Lines
public import QINilpotent.PaperI.StationaryVelocity.Data
public import QINilpotent.PaperI.MarkSmall.Base
public import QINilpotent.PaperI.FirstVelocity.Centred

/-! The unmodified ordinary error, read in every scalar coordinate before any gauge change. -/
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

noncomputable def error (e : ExpChart G L) (F : Cocycle μ G d)
    (θ : L →ₗ[ℝ] Values M (Hilbert μ)) (g : G) (ω : Ω) :=
  O.p (F.b g ω) - O.p (Mark.mean μ (θ (e.exp.symm g)))

omit [IsTopologicalGroup G] [FiniteDimensional ℝ V] in
theorem error_moments (g : G) : HasMoments μ (error O e F θ g) :=
  ((F.moments g).linear O.p).sub (.const _)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ M] in
theorem projected_first (Q : Split D) (x : M) : O.p (Q.pr 0 x) = O.p x := by
  have hh : series D 1 ≤ LinearMap.ker O.p := by
    rw [series_succ]
    apply Submodule.span_le.mpr
    rintro _ ⟨u,v,_,rfl⟩
    exact O.kill u v
  rw [Q.pr_apply,Q.tail_zero,map_sub,LinearMap.mem_ker.mp (hh (Q.mem 1 x)),sub_zero]

variable (h : F.Marked e S θ)

include h D

omit [IsTopologicalGroup G] [FiniteDimensional ℝ V] in
theorem error_eq (f : Dual ℝ V) (g : G) :
    (fun ω => f (error O e F θ g ω)) =ᵐ[μ]
      ⇑(Scalar.integral e S (((initial e S d θ).original O).flip f) g) := by
  obtain ⟨Q⟩ := split_exists D
  have he := h.velocity.integrated Q h.acts h.strong (f.comp O.p) g
  have eq : (f.comp O.p).comp (Q.pr 0) = f.comp O.p := by
    ext x
    simp [projected_first D O Q]
  simp only [Cocycle.errorForm,eq] at he
  filter_upwards [he] with ω he'
  simp only [Cocycle.defect,Cocycle.marking,LinearMap.comp_apply,projected_first D O Q] at he'
  simp only [error,map_sub]
  exact he'

include hw in
omit [IsTopologicalGroup G] in
theorem marked_rows [IsIsometricSMul G G]
    (bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 1 ≤ r → ∀ g, dist 1 g ≤ r →
      lpNorm (error O e F θ g) 2 μ ≤ K*w r) :
    Rows e S ((initial e S d θ).original O) w := by
  obtain ⟨K,hK,k⟩ := bound
  apply rows_of_metric hw
  intro f
  refine ⟨‖f.toContinuousLinearMap‖*K,by positivity,fun r hr g hg => ?_⟩
  rw [← size_two,size,← lp_ae _ (error_eq D O h f g),mul_assoc]
  exact (lp_clm (error_moments O g) f.toContinuousLinearMap (by simp : (2:ℝ≥0∞) ≠ ∞)).trans
    (mul_le_mul_of_nonneg_left (k r hr g hg) (norm_nonneg _))

end Threshold

end QINilpotent.PaperI
