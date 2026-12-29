module

public import QINilpotent.PaperII.ShortLeaves.End
public import QINilpotent.PaperII.Contact.Low

/-! Contact equation short:upper, comparing the original embedding with the included projection. Both curves have velocities along the same source line. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Stratified Admissible Flow Variation MatrixGroup Orbit RowCriterion
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] {J : Subgroup (V ≃ₗ[ℝ] V)}
    {T : Submodule ℝ (V →L[ℝ] V)} {d : Loss.System J T W}
    {G L : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {i : d.row 0 →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] [LocallyCompactSpace G] [IsIsometricSMul G G]
    {N M : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {e' : ExpChart N M} {j : V →ₗ[ℝ] M} {D' : Dilations N} {c' : ℕ}
    {Q : Stratified e' D' j c'} [LocallyCompactSpace N] [IsIsometricSMul N N]
    (P : Projected d H Q μ)

namespace Projected

theorem upper :
    ∀ᵐ x ∂μ, ∀ v, diff e i P.w x v =
      contactValue e' (j (H.pansuBlock P.F x v).val) (P.w x) (j (diff e i P.g x v)) := by
  obtain ⟨_,q⟩ := Q.horizontal.proj_lip
  let a := Q.horizontal.p ∘ P.f
  let b := Q.horizontal.p ∘ P.incl ∘ P.F
  have ha : LocallyLipschitz a := q.locallyLipschitz.comp P.lip
  have hb : LocallyLipschitz b := q.locallyLipschitz.comp P.ref_lip
  have eq : P.g = fun x => a x - b x := funext fun _ => by
    simp only [a,b,Function.comp_apply,g,Q.horizontal.add,Q.horizontal.inv,neg_add_eq_sub]
  filter_upwards [P.reference,basis_ae H μ ha,basis_ae H μ hb,diff_sub H μ ha hb]
    with x h p r k
  let Z := ((e'.ad (P.w x)).toLinearMap.comp j).comp
    ((d.row 0).subtype.comp (H.pansuBlock P.F x))
  let Y := ((e'.psi (P.w x)).toLinearMap.comp j).comp (diff e i P.g x)
  suffices d₁ : diff e i P.w x = Z + Y from fun v => LinearMap.congr_fun d₁ v
  apply (finBasis ℝ (d.row 0)).ext
  intro l
  let v := finBasis ℝ (d.row 0) l
  let γ (t : ℝ) := x * e.exp (t • i v)
  have f₁ := Q.lift_velocity (f := P.f ∘ γ) (P.lip.comp (H.line_local x v)) (p l)
  have f₂ := Q.lift_velocity (f := (P.incl ∘ P.F) ∘ γ) (P.ref_lip.comp (H.line_local x v)) (r l)
  have rel := ExpChart.relative_velocity Q.smooth f₂ f₁
  rw [← map_sub,show diff e i b x v = _ from h v] at rel
  rw [diff_basis,LinearMap.add_apply]
  dsimp only [Z,Y,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,Submodule.subtype_apply]
  rw [eq,k,LinearMap.sub_apply,show diff e i b x _ = _ from h _]
  simpa only [Stratified.slope,Stratified.along,w,Function.comp_apply,γ,
    zero_smul,e.zero,mul_one] using! rel.deriv

theorem second :
    ∀ᵐ x ∂μ, ∀ v, diff e i (fun x => Q.layer 1 (P.w x)) x v =
      e'.ad (j (P.g x)) (j (H.pansuBlock P.F x v).val) +
      (1/2 : ℝ) • e'.ad (j (P.g x)) (j (diff e i P.g x v)) := by
  filter_upwards [P.upper,Admissible.chain H μ P.w_local
    (Q.layer 1).toContinuousLinearMap.differentiable] with x h k v
  rw [ContinuousLinearMap.fderiv] at k
  change diff e i ((Q.layer 1).toContinuousLinearMap ∘ P.w) x v = _
  rw [k,LinearMap.comp_apply,h]
  change Q.layer 1 (contactValue _ _ _ _) = _
  rw [Q.contact_second,← Q.incl_first,P.first,contactSecond,ExpChart.ad_skew Q.smooth,neg_neg]

end Projected

end QINilpotent.PaperII.Short
