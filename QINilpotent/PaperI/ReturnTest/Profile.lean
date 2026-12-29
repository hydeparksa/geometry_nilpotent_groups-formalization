module

public import QINilpotent.PaperI.ListChange.Theorem
public import QINilpotent.PaperI.ListLetters.Weighted
public import QINilpotent.PaperI.ListInside.All
public import QINilpotent.PaperI.EstimateFlux.Right
public import QINilpotent.PaperII.Average.Derivative

/-! Paper I §4. A single kernel reproduces polynomial values at the
origin. This formulation makes it independent of the list exponents. -/
@[expose] public section
namespace QINilpotent.PaperI.Returns
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure Estimates Transfer
open PaperII (Dilations Stratified OrthogonalAction)
open PaperII.OrthogonalAction (diff)
open Areas (Bound BoxCost sample sample_cont paired shifted shifted_cont atHeight atHeight_apply)
open scoped CompactlySupported

variable {G L V ι : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {σ : DyadicLaw G} {w : ι → L} {a : ι → ℝ}
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} {H : Stratified e δ i c}
    {φ ψ : Kernel e} {m : ℕ}
variable [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    {ξ : Measure L} [IsAddHaarMeasure ξ]

structure Profile (ξ : Measure L) [IsAddHaarMeasure ξ] (m : ℕ) (φ : Kernel e) : Prop where
  unit : mass ξ φ = 1
  eval : ∀ p : L → ℂ, Poly m p → (∫ x, value φ x • p x ∂ξ) = p 0

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L] in
theorem homogeneous_constant {p : L → ℂ} (h : Scales e δ 0 0 p) (hp : Continuous p) (x : L) :
    p x = p 0 := by
  refine tendsto_nhds_unique tendsto_const_nhds (((hp.tendsto 0).comp (shrink e δ x)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr
  simpa only [pow_zero,one_smul,Function.comp_apply] using h r hr x

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L] in
theorem homogeneous_origin {p : L → ℂ} (h : Scales e δ m 0 p) (hm : 0 < m) : p 0 = 0 := by
  have t := h 2 (by norm_num) 0
  rw [map_zero,pow_zero,one_smul] at t
  have d := sub_ne_zero.mpr (one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) hm.ne').ne'
  apply (smul_eq_zero.mp _).resolve_left d
  rw [sub_smul,one_smul,← t,sub_self]

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem weighted_origin (hm : mass ξ φ = 1) (h : Cancel ξ δ m φ)
    {p : L → ℂ} (hp : Weighted e δ m p) : (∫ x, value φ x • p x ∂ξ) = p 0 := by
  induction hp with
  | zero => simp
  | @piece j q le sm scale =>
    rcases Nat.eq_zero_or_pos j with rfl|hj
    · have eq : q = fun _ => q 0 := funext (homogeneous_constant scale sm.continuous)
      rw [eq]
      dsimp only
      rw [integral_smul_const,show (∫ x, value φ x ∂ξ) = 1 from hm,one_smul]
    rw [homogeneous_origin scale hj]
    exact h _ hj le q sm.continuous scale
  | add p q a b =>
    simp only [smul_add]
    rw [integral_add (pairing_integrable ξ _ p.continuous)
      (pairing_integrable ξ _ q.continuous),a,b]

theorem profile (H : Stratified e δ i c) (ξ : Measure L) [IsAddHaarMeasure ξ] (m : ℕ) :
    ∃ φ : Kernel e, Profile ξ m φ := by
  obtain ⟨φ,j,h⟩ := exists_cancel H ξ (c*(m-1))
  exact ⟨φ,j,fun p hp => weighted_origin j h (hp.weighted H)⟩

end QINilpotent.PaperI.Returns
