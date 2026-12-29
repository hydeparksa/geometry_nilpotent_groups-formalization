module

public import QINilpotent.PaperII.ShortSigned.Fibre
public import QINilpotent.PaperII.RowCriterion.Lipschitz

/-! The label log(fu⁻¹) is stationary along every line on which the horizontal velocities agree. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Weak Admissible Fibres Stratified
variable {G L V : Type*}
    [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [LocallyCompactSpace G] {B : G ≃ G}
    {J K : ℝ≥0} {A : G →* G} {F : G → G} {C : ℝ}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] [FiniteDimensional ℝ V]
    {s W U : Set G} {a : ℝ}
    {N M E : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : ExpChart N M} {j : E →ₗ[ℝ] M} {D' : Dilations N} {c' : ℕ}
    {Q : Stratified d D' j c'} [LocallyCompactSpace N] [IsIsometricSMul N N]
    {π : N →* G} {ι : G →* N} {f u : G → N} {k l : ℝ≥0}

omit [FiniteDimensional ℝ M] [LocallyCompactSpace N] [IsIsometricSMul N N] in
theorem label_velocity {a b : ℝ → N} {X : M} {t : ℝ}
    (law : ContDiff ℝ ∞ d.product) (h : d.leftVelocity a X t) (k : d.leftVelocity b X t) :
    HasDerivAt (fun s => d.exp.symm (a s * (b s)⁻¹)) 0 t := by
  let v (s : ℝ) := d.exp.symm ((a t)⁻¹ * a s)
  let w (s : ℝ) := d.exp.symm ((b t)⁻¹ * b s)
  have p := d.product_deriv (show HasDerivAt v X t from h)
    (show HasDerivAt (fun s => -w s) (-X) t from HasDerivAt.neg k)
    (by simp [v,← d.zero]) (by simp [w,← d.zero])
  have q := (d.Ad (b t)).hasFDerivAt.comp_hasDerivAt t p
  have eq (s : ℝ) : d.Ad (b t) (d.product (v s,-w s)) =
      d.exp.symm ((a t*(b t)⁻¹)⁻¹ * (a s*(b s)⁻¹)) := by
    apply d.exp.injective
    simp only [d.exp_Ad,ExpChart.product,d.neg,v,w,d.exp.apply_symm_apply]
    group
  have z : d.leftVelocity (fun s => a s*(b s)⁻¹) 0 t := by
    simpa only [ExpChart.leftVelocity,Function.comp_def,eq,add_neg_cancel,map_zero] using! q
  simpa only [map_zero] using z.log law

include Q in
omit [Group G] [IsIsometricSMul G G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [FiniteDimensional ℝ E] in
theorem label_local (a : LocallyLipschitz f) (b : LocallyLipschitz u) :
    LocallyLipschitz (fun x => d.exp.symm (f x * (u x)⁻¹)) := by
  have h := (Q.smooth.of_le (m := 1) (by simp)).locallyLipschitz.comp
    ((Q.log_local.comp a).prodMk (Q.log_local.comp b).neg)
  simpa only [Function.comp_def,Pi.neg_apply,ExpChart.product,d.neg,d.exp.apply_symm_apply] using! h

include H in
theorem label_derivative (a : LocallyLipschitz f) (b : LocallyLipschitz u)
    (t : ∀ᵐ x ∂μ, x ∈ s →
      diff e i (Q.horizontal.p ∘ f) x = diff e i (Q.horizontal.p ∘ u) x) :
    ∀ᵐ x ∂μ, x ∈ s → diff e i (fun x => d.exp.symm (f x * (u x)⁻¹)) x = 0 := by
  obtain ⟨_,q⟩ := Q.horizontal.proj_lip
  filter_upwards [basis_ae H μ (q.locallyLipschitz.comp a),
    basis_ae H μ (q.locallyLipschitz.comp b),t] with x fa fb ht m
  apply (finBasis ℝ V).ext
  intro r
  let v := finBasis ℝ V r
  have da := Q.lift_velocity (f := fun t : ℝ => f (x * e.exp (t • i v)))
    (a.comp (H.line_local x v)) (fa r)
  have db := Q.lift_velocity (f := fun t : ℝ => u (x * e.exp (t • i v)))
    (b.comp (H.line_local x v)) (fb r)
  rw [ht m] at da
  rw [diff_basis]
  exact (label_velocity Q.smooth da db).deriv

end QINilpotent.PaperII.Short
