module

public import QINilpotent.PaperII.ShortProjection.Generic
public import QINilpotent.PaperII.Loss.Coordinates

/-! Remove the lowering part of the generic rotation. The adjusted transformation preserves the original face and all projected determinants. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Variation MatrixGroup Orbit Generic
open QINilpotent.PaperII.Span Strings Diagram Parabolic Chart Roots NormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {J : Subgroup (E ≃ₗ[ℝ] E)} {A B X : E →L[ℝ] E} {a : E ≃ₗ[ℝ] E}
    {U : Submodule ℝ E} {G : Type*} [MeasurableSpace G] {μ : Measure G} [SFinite μ]
    [MeasurableSpace (U →L[ℝ] E)] [BorelSpace (U →L[ℝ] E)] {u : G → U →L[ℝ] E}

omit [MeasurableSpace (U →L[ℝ] E)] [BorelSpace (U →L[ℝ] E)] in
theorem orbit_pull (p : operator a ∈ MatrixGroup.principal J)
    {F : Submodule ℝ E} (h : push (operator a) F ∈ orbit J U) : F ∈ orbit J U := by
  obtain ⟨B,hB,e⟩ := h
  exact ⟨_,principal_mul (principal_inv p) hB,
    by dsimp only at e ⊢;rw [push_mul,e,← push_mul,Adapted.inv_op,push_one]⟩

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {T : Submodule ℝ (E →L[ℝ] E)}
    (d : Loss.System J T W) [MeasurableSpace (d.row 0 →L[ℝ] E)]
    [BorelSpace (d.row 0 →L[ℝ] E)] {v : G → d.row 0 →L[ℝ] E}

theorem adjust (m : Measurable v) :
    ∃ a : E ≃ₗ[ℝ] E, operator a ∈ MatrixGroup.principal J ∧ push (operator a) (d.row 0) = d.row 0 ∧
      ∀ᵐ x ∂μ, push (operator a) (LinearMap.range (v x).toLinearMap) ∈ orbit J (d.row 0) →
        Transverse (d.row 0) (push (operator a) (LinearMap.range (v x).toLinearMap)) := by
  obtain ⟨B,hB,b,good⟩ := generic (μ := μ) d.closed m
  have t : Transverse (d.row 0) (push B (d.row 0)) := by
    have q := Generic.trans b
    change Transverse (d.row 0) (push B (LinearMap.range (d.row 0).subtype)) at q
    rwa [Submodule.range_subtype] at q
  have u : push B (d.row 0) ∈ (fun X => push (exp X) (d.row 0)) ''
      (lowering J d.direction : Set _) :=
    (common_chart d.torus d.closed d.polar d.exposed) ▸
      (show push B (d.row 0) ∈ {F ∈ orbit J (d.row 0) | Transverse (d.row 0) F} from
        ⟨⟨B,hB,rfl⟩,t⟩)
  obtain ⟨X,p,eq⟩ := u
  have mn := (lowering J d.direction).neg_mem p
  let C := exp (-X) * B
  have hc : C ∈ MatrixGroup.principal J :=
    principal_mul (d.closed.exp_principal (raising_le _ _ mn)) hB
  obtain ⟨a,_,ha⟩ := principal_sub J hc
  have pc := ha.symm ▸ hc
  refine ⟨a,pc,?_,?_⟩
  · have eq' : exp (-X) * exp X = 1 := by
      let := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
      rw [← exp_add_of_commute (Commute.neg_left (Commute.refl X)),neg_add_cancel,exp_zero]
    rw [ha,show C = exp (-X) * B from rfl,push_mul,← eq,← push_mul,eq',push_one]
  filter_upwards [good] with x hx h'
  have passing := passes.mp (hx (orbit_pull pc h'))
  refine Generic.trans (passes.mpr ?_)
  intro r s hs
  rw [ha] at hs
  change (d.row 0).orthogonalProjectionOnto (exp (-X) (B (v x r))) =
    (d.row 0).orthogonalProjectionOnto (exp (-X) (B (v x s))) at hs
  unfold Loss.System.row at hs
  rw [Chart.project d.torus d.exposed mn,Chart.project d.torus d.exposed mn] at hs
  exact passing hs

end QINilpotent.PaperII.Short
