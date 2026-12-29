module

public import QINilpotent.PaperII.Cofactor.Horizontal
public import QINilpotent.PaperII.Contact.Velocity

/-! At a Pansu point the ordinary derivatives on all horizontal
lines exist simultaneously. We pass from the right slope to the left
one by reversing direction and lift the projected velocity. -/
@[expose] public section
namespace QINilpotent.PaperII.Stratified
open Module NNReal MeasureTheory Measure Filter Topology Metric Set
open scoped ContDiff
open Weak

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    [LocallyCompactSpace G] [IsIsometricSMul G G] {F : G → G} {x : G}

omit [LocallyCompactSpace G] [IsIsometricSMul G G] in
theorem block_right (h : pansuAt D F x) (Y : V) :
    Tendsto (fun r : ℝ => r⁻¹ • (H.horizontal.p (F (x * e.exp (r • i Y))) -
      H.horizontal.p (F x))) (𝓝[>] 0) (𝓝 (H.pansuBlock F x Y)) := by
  obtain ⟨A,lim,ha⟩ := h
  have eq : H.pansuBlock F x Y = H.horizontal.p (A (e.exp (i Y))) := by
    change H.first (pansu e D F x (i Y)) = H.first (e.exp.symm _)
    rw [lim.pansu_eq ha,e.logHom_apply]
  rw [eq]
  apply ((H.horizontal.cont.tendsto _).comp (lim (e.exp (i Y)))).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  rw [Function.comp_apply,projected_rescale H.horizontal F x hr',H.scale hr',map_smul]

omit [LocallyCompactSpace G] [IsIsometricSMul G G] in
theorem block_deriv (h : pansuAt D F x) (Y : V) :
    HasDerivAt (along e (i Y) (H.horizontal.p ∘ F) x) (H.pansuBlock F x Y) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero,← nhdsLT_sup_nhdsGT,tendsto_sup]
  simp only [along,zero_add,zero_smul,e.zero,mul_one,Function.comp_apply]
  refine ⟨?_,H.block_right h Y⟩
  have tn : Tendsto (fun r : ℝ => -r) (𝓝[<] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using! (tendsto_id.mono_left (nhdsWithin_le_nhds
      (s := Iio (0 : ℝ)) (a := 0))).neg,
      eventually_mem_nhdsWithin.mono fun _ hr => neg_pos.mpr hr⟩
  simpa only [Function.comp_def,inv_neg,neg_smul,map_neg,smul_neg,neg_neg] using!
    ((H.block_right h (-Y)).comp tn).neg

variable [FiniteDimensional ℝ V]

theorem pansu_velocity (hf : LocallyLipschitz F) (h : pansuAt D F x) (Y : V) :
    e.leftVelocity (fun t : ℝ => F (x * e.exp (t • i Y))) (i (H.pansuBlock F x Y)) 0 :=
  H.lift_velocity (hf.comp (H.line_local x Y)) (H.block_deriv h Y)

omit [FiniteDimensional ℝ L] [LocallyCompactSpace G] [IsIsometricSMul G G] [FiniteDimensional ℝ V] in
include H in
theorem velocity_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {η : G → E} (hη : Weak.smooth e η) {f : ℝ → G} {X : L} {t : ℝ} (hd : e.leftVelocity f X t) :
    HasDerivAt (fun s => η (f s)) (gradient e η (f t) X) t := by
  have he : e.exp.symm ((f t)⁻¹ * f t) = 0 := by
    rw [inv_mul_cancel,← e.zero,e.exp.symm_apply_apply]
  have df : HasFDerivAt (fun z => η (f t * e.exp z)) (gradient e η (f t))
      (e.exp.symm ((f t)⁻¹ * f t)) := by
    rw [he]
    exact ((smoothLaw.translate H.smooth hη _).differentiable (by simp) _).hasFDerivAt
  simpa only [Function.comp_def,e.exp.apply_symm_apply,mul_inv_cancel_left] using!
    df.comp_hasDerivAt t hd

theorem pansu_chain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {η : G → E} (hf : LocallyLipschitz F) (h : pansuAt D F x) (hη : Weak.smooth e η) (Y : V) :
    HasDerivAt (along e (i Y) (η ∘ F) x) (gradient e η (F x) (i (H.pansuBlock F x Y))) 0 := by
  simpa only [zero_smul,e.zero,mul_one] using!
    H.velocity_eval hη (H.pansu_velocity hf h Y)

theorem cofactor_chain {η : G → ℝ} (hf : LocallyLipschitz F) (h : pansuAt D F x)
    (hη : Weak.smooth e η) (Y : V) :
    HasDerivAt (along e (i (H.cofactorField F Y x)) (η ∘ F) x)
      (signed e D F x * gradient e η (F x) (i Y)) 0 := by
  simpa only [H.block_cofactor hf,map_smul,smul_eq_mul] using!
    H.pansu_chain hf h hη (H.cofactorField F Y x)

end QINilpotent.PaperII.Stratified
