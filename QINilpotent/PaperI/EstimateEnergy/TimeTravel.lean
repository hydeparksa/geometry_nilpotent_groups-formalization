module

public import QINilpotent.PaperI.EstimateEnergy.TimeAverage
public import QINilpotent.PaperI.PowerTravel.Compact
public import QINilpotent.PaperII.Weak.Regular

/-!
# Approximation by a dilated compact kernel

A compact set lies in some power of the unit generator segments. After
dilation, each segment either costs a first derivative times the radius,
or costs a time increment at the corresponding smaller scale.
-/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Heat.Energy
open Set MeasureTheory Measure PaperII PaperII.Weak Cuts OrthogonalAction Powers
open scoped Pointwise

universe u

variable {G : Type*} [Group G] [MetricSpace G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} (hS : S.Strong) (A : GradedScale e)
    {ι : Type*} {w : ι → L} {n a : ℕ} {r M : ℝ} {Y : L} {f : E}

private theorem telescope (ρ : OrthogonalAction G E) (hM : 0 ≤ M)
    (step : ∀ j, ∀ z : ℝ, |z| ≤ 1 → ‖ρ.act (e.exp (z • w j)) f-f‖ ≤ M)
    {g : G} (hg : g ∈ steps e w ^ n) : ‖ρ.act g f-f‖ ≤ n*M := by
  induction n generalizing g with
  | zero =>
    rw [pow_zero] at hg
    rw [show g = 1 from hg,ρ.one,sub_self,norm_zero,Nat.cast_zero,zero_mul]
  | succ n ih =>
    rw [pow_succ] at hg
    obtain ⟨x,hx,y,hy,rfl⟩ := hg
    have bound : ‖ρ.act y f-f‖ ≤ M := by
      rcases hy with rfl | hy
      · simpa only [ρ.one,sub_self,norm_zero] using hM
      obtain ⟨j,z,hz,rfl⟩ := mem_iUnion.mp hy
      exact step j z (abs_le.mpr hz)
    rw [ρ.mul,Nat.cast_succ,add_mul,one_mul,add_comm]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (ρ.act x f) _).trans
    rw [← map_sub,ρ.norm]
    exact add_le_add bound (ih hx)

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [CompleteSpace E]

theorem unit_kernel [FiniteDimensional ℝ L] (e : ExpChart G L) :
    ∃ φ : Kernel e, (∫ g, φ.val g ∂μ) = 1 := by
  obtain ⟨φ,_,hφ,eq⟩ := test_bump (e := e) (Ω := univ) (x := 1)
    (U := univ) Filter.univ_mem (Subset.refl _)
  have h : 0 < ∫ g, φ.val g ∂μ :=
    (test_cont φ).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (test_compact φ) hφ (x := 1) (by rw [eq]; exact one_ne_zero)
  refine ⟨(∫ g, φ.val g ∂μ)⁻¹ • φ,?_⟩
  change (∫ g, (∫ y, φ.val y ∂μ)⁻¹ • φ.val g ∂μ) = 1
  rw [integral_smul,smul_eq_mul,inv_mul_cancel₀ h.ne']

theorem average_error {φ : Kernel e} (mass : (∫ g, φ.val g ∂μ) = 1)
    (cover : tsupport φ.val ⊆ steps e w ^ n)
    (hy : ∀ t > 0, A.act t Y = t^(a*2) • Y)
    (hr : r ∈ Ioc (0:ℝ) 1) (hM : 0 ≤ M)
    (axes : ∀ j, w j = Y ∨ ∃ (k : ℕ) (v : E), 0 < k ∧
      (∀ t > 0, A.act t (w j) = t^k • w j) ∧ S.HasD e (w j) f v ∧ ‖v‖ ≤ M) :
    ‖f - (scaledAction hS A r).average μ φ f‖ ≤
      cost μ φ * n * (M*r + oscillation (fun z => S.T (e.exp (z • Y)) f) f (a*2) r) := by
  let ρ := scaledAction hS A r
  let ω := oscillation (fun z => S.T (e.exp (z • Y)) f) f (a*2) r
  have hr' := hr.1
  have time (z : ℝ) (hz : |z| ≤ r^(a*2)) : ‖S.T (e.exp (z • Y)) f-f‖ ≤ ω :=
    le_oscillation (fun t => S.norm (e.exp (t • Y)) f) hz
  have nonneg : 0 ≤ ω :=
    (norm_nonneg _).trans (time 0 (by rw [abs_zero]; positivity))
  have step (j : ι) (z : ℝ) (hz : |z| ≤ 1) :
      ‖ρ.act (e.exp (z • w j)) f-f‖ ≤ M*r + ω := by
    change ‖S.T (A.hom r _) f-f‖ ≤ _
    rw [A.hom_exp,map_smul (A.act r)]
    rcases axes j with hj | ⟨k,v,hk,hw,hd,hv⟩
    · rw [hj,hy r hr',smul_smul]
      apply le_add_of_nonneg_of_le (by positivity)
      apply time
      rw [abs_mul,abs_of_pos (pow_pos hr' _)]
      exact mul_le_of_le_one_left (by positivity) hz
    · rw [hw r hr',smul_smul]
      apply le_add_of_le_of_nonneg _ nonneg
      apply (orbit_lipschitz hd _).trans
      rw [abs_mul,abs_of_pos (pow_pos hr' _)]
      exact mul_le_mul hv ((mul_le_of_le_one_left (pow_pos hr' k).le hz).trans
        (pow_le_of_le_one hr'.le hr.2 hk.ne')) (by positivity) hM
  have int := (test_cont φ).integrable_of_hasCompactSupport (μ := μ) (test_compact φ)
  have eq : f - ρ.average μ φ f = ∫ g, φ.val g • f - φ.val g • ρ.act g f ∂μ := by
    rw [integral_sub (int.smul_const f) (ρ.integrable μ φ f),
      integral_smul_const,mass,one_smul,avg]
  rw [eq]
  refine (norm_integral_le_of_norm_le (int.norm.mul_const (n * (M*r+ω))) ?_).trans_eq ?_
  · filter_upwards with g
    rw [← smul_sub,norm_smul,norm_sub_rev]
    by_cases h : φ.val g = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_left (telescope ρ (by positivity) step
      (cover (subset_tsupport _ h))) (norm_nonneg _)
  · rw [integral_mul_const,mul_assoc]
    rfl

end QINilpotent.PaperI.Estimates.Heat.Energy
