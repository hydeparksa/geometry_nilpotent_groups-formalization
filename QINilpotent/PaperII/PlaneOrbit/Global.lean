module

public import QINilpotent.PaperII.PlaneOrbit.Quotient

/-! Analytic continuation of the chart to every point with non-zero leading coefficient. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering WallVolume NormedSpace
open scoped Submodule

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}

namespace Data
variable (d : Data M D α U) (h : Summit M D μ x)
variable {I : Type*} [Fintype I] {b : OrthonormalBasis I ℝ U}
variable {F E : Submodule ℝ V} {s t : ℝ}
variable [FiniteDimensional ℝ U] {f : (V →L[ℝ] V) →L[ℝ] ℝ} {F' : (V →L[ℝ] V) →L[ℝ] U}

omit [FiniteDimensional ℝ U] in
theorem cleared_iff (b : OrthonormalBasis I ℝ U) (F : (V →L[ℝ] V) →L[ℝ] U)
    (r : ‖(coroot α).val‖ < (n:ℝ)) (m : A ∈ operators M) (l : lead x A ≠ 0) :
    d.cleared n (lead x) (-F) A * A ∈ preserving (d.enlarged b x) ↔
      push A (d.enlarged b x) = d.translated b x ((lead x A)⁻¹ • F A) := by
  rw [d.cleared_eval r l,smul_mul_assoc,Submodule.smul_mem_iff _ (pow_ne_zero _ l),
    d.translated_iff b m,_root_.neg_apply,smul_neg]

include h

theorem global_quotient (p : 0 < μ (coroot α)) (b : OrthonormalBasis I ℝ U) :
    ∃ F : (V →L[ℝ] V) →L[ℝ] U, ∀ A ∈ MatrixGroup.principal M, lead x A ≠ 0 →
      push A (d.enlarged b x) = d.translated b x ((lead x A)⁻¹ • F A) := by
  obtain ⟨F,z⟩ := d.local_quotient h p b
  obtain ⟨n,r⟩ := exists_nat_gt ‖(coroot α).val‖
  let g (A : V →L[ℝ] V) := d.cleared n (lead x) (-F) A * A
  have a : AnalyticOnNhd ℝ g univ := fun A m =>
    (d.cleared_analytic n (lead x) (-F) A m).mul analyticAt_id
  have t : ∀ᶠ B in 𝓝 1, B ∈ operators M → g B ∈ preserving (d.enlarged b x) := by
    filter_upwards [z] with B v
    intro m
    exact (d.cleared_iff b F r m (v m).1).mpr (v m).2
  exact ⟨F,fun A m l => (d.cleared_iff b F r (principal_sub _ m) l).mp
    (preserve_analytic (g := g) m a t d.closed)⟩

end Data

end QINilpotent.PaperII.RankOne
