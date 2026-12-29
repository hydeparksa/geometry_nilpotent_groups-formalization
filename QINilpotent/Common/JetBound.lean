module

public import QINilpotent.Common.Jet
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! On bounded input sets every fixed jet has a bound and a Lipschitz
estimate with respect to the integral of the input error. It suffices
to prove this at order zero for an arbitrary smooth profile. -/
@[expose] public section
namespace QINilpotent.Profile
open Module MeasureTheory Measure Filter Topology Set Metric
open scoped ContDiff

universe u

variable {E Z : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {P : (E × Z) × W → Z}
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) [IsFiniteMeasureOnCompacts μ] {K : Set Y} {f : Y → W}
    [FiniteDimensional ℝ Z] {U : Set E} {A : Set W}
    (hK : IsCompact K) (hU : IsCompact U) (hA : IsCompact A) (h : ContDiff ℝ ∞ P)
include hK hU hA h

omit [T2Space Y] [BorelSpace Y] in
theorem iterate_bound (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ p ∈ U, ∀ f : Y → W, MapsTo f K A → ‖iterate μ K P f n p‖ ≤ B := by
  induction n with
  | zero => exact ⟨1,one_pos,fun _ _ _ _ => by simp [iterate]⟩
  | succ n ih =>
    obtain ⟨B,_,hb⟩ := ih
    obtain ⟨M,hm⟩ := ((hU.prod (isCompact_closedBall (0 : Z) B)).prod hA).exists_bound_of_continuousOn
      h.continuous.continuousOn
    refine ⟨max 1 (M * μ.real K),lt_of_lt_of_le one_pos (le_max_left _ _),fun p hp f hf => ?_⟩
    rw [iterate]
    refine le_trans (norm_setIntegral_le_of_norm_le_const hK.measure_lt_top ?_) (le_max_right _ _)
    intro y hy
    exact hm _ ⟨⟨hp,mem_closedBall.mpr (by rw [dist_zero_right]; exact hb p hp f hf)⟩,hf hy⟩

theorem iterate_difference (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ U, ∀ f g : Y → W, Continuous f → Continuous g →
      MapsTo f K A → MapsTo g K A →
        dist (iterate μ K P f n p) (iterate μ K P g n p) ≤ C * ∫ y in K, dist (f y) (g y) ∂μ := by
  induction n with
  | zero =>
    refine ⟨1,one_pos,fun p _ f g _ _ _ _ => ?_⟩
    rw [iterate,iterate,dist_self,one_mul]
    exact integral_nonneg fun _ => dist_nonneg
  | succ n ih =>
    obtain ⟨C,hC,bd⟩ := ih
    obtain ⟨B,_,hb⟩ := iterate_bound μ hK hU hA h n
    let S := (U ×ˢ closedBall (0 : Z) B) ×ˢ A
    have comp : IsCompact S := (hU.prod (isCompact_closedBall (0 : Z) B)).prod hA
    obtain ⟨D,lip⟩ := (h.of_le (m := 1) (by simp)).locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact comp
    refine ⟨((D : ℝ)+1) * (μ.real K * C + 1),by positivity,?_⟩
    intro p hp f g cf cg hf hg
    let F (a : Y → W) (y : Y) := ((p,iterate μ K P a n p),a y)
    have mem {a : Y → W} (ha : MapsTo a K A) {y : Y} (hy : y ∈ K) : F a y ∈ S :=
      ⟨⟨hp,mem_closedBall.mpr (by rw [dist_zero_right]; exact hb p hp a ha)⟩,ha hy⟩
    have hi {a : Y → W} (ha : Continuous a) : IntegrableOn (fun y => P (F a y)) K μ :=
      (h.continuous.comp (continuous_const.prodMk ha)).continuousOn.integrableOn_compact hK
    let d y := dist (f y) (g y)
    let e := ∫ y in K, d y ∂μ
    have he : 0 ≤ e := integral_nonneg fun _ => dist_nonneg
    have di : IntegrableOn d K μ := (cf.dist cg).continuousOn.integrableOn_compact hK
    have ci : IntegrableOn (fun _ => C * e) K μ := integrableOn_const hK.measure_lt_top.ne
    rw [iterate,iterate,dist_eq_norm,← integral_sub (hi cf) (hi cg)]
    refine (norm_integral_le_of_norm_le (((ci.add di).const_mul ((D : ℝ)+1))) ?_).trans ?_
    · filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
      rw [← dist_eq_norm]
      refine (lip.dist_le_mul _ (mem hf hy) _ (mem hg hy)).trans ?_
      apply mul_le_mul (le_add_of_nonneg_right zero_le_one) _ dist_nonneg (by positivity)
      simp only [F,Prod.dist_eq,dist_self,Pi.add_apply]
      exact max_le (max_le (by unfold d; positivity)
        ((bd p hp f g cf cg hf hg).trans (le_add_of_nonneg_right dist_nonneg)))
          (le_add_of_nonneg_left (mul_nonneg hC.le he))
    · rw [integral_const_mul,integral_add' ci di,setIntegral_const,smul_eq_mul]
      change ((D : ℝ)+1) * (μ.real K * (C * e) + e) ≤ _ * e
      exact le_of_eq (by ring)

variable [FiniteDimensional ℝ E] {T : Type u} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {J : (E → Z) → E → T}

theorem jet_estimates (hj : IsJet E Z J) (n : ℕ) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ p ∈ U, ∀ f : Y → W, Continuous f → MapsTo f K A →
      ‖J (iterate μ K P f n) p‖ ≤ B ∧ ∀ g : Y → W, Continuous g → MapsTo g K A →
        dist (J (iterate μ K P f n) p) (J (iterate μ K P g n) p) ≤
          C * ∫ y in K, dist (f y) (g y) ∂μ := by
  obtain ⟨Q,hq,eq⟩ := hj.represent μ hK h
  have := hj.finite
  obtain ⟨B,hB,bd⟩ := iterate_bound μ hK hU hA hq n
  obtain ⟨C,hC,df⟩ := iterate_difference μ hK hU hA hq n
  refine ⟨B,C,hB,hC,fun p hp f cf hf => ?_⟩
  rw [eq f cf]
  refine ⟨bd p hp f hf,fun g cg hg => ?_⟩
  rw [eq g cg]
  exact df p hp f g cf cg hf hg

end QINilpotent.Profile
