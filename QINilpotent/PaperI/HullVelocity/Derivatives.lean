module

public import QINilpotent.PaperI.HullVelocity.Data

/-! The pointwise logarithmic derivative on the hull is the strong derivative in all finite moments. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Metric

open Geometry

universe u
variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    {L : Type u} {M : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M}
variable [IsTopologicalGroup G] [IsTopologicalGroup H]
    {B : Set G} {R : Set H} (T : Family e d B R)
variable {Ω : Type u} [TopologicalSpace Ω] (π : Ω ≃ₜ T.carrier)

namespace Family

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem line_derivative (a : L) (ω : Ω) :
    HasDerivAt (fun t : ℝ => T.log π (e.exp (t • a)) ω) (T.jet π ω a) 0 := by
  obtain ⟨p,hp⟩ := T.formula π ω
  let f (z : L) := T.log π (e.exp z) ω
  have hf : DifferentiableAt ℝ f 0 := by
    refine ((Atlas.smooth T.law T.out p).differentiable (by simp) 0).congr_of_eventuallyEq ?_
    filter_upwards [closedBall_mem_nhds (0:L) T.atlas.pos] with z hz
    exact hp z (by simpa only [mem_closedBall,dist_zero_right] using hz)
  have h : HasDerivAt (fun t : ℝ => t • a) a 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const a
  have hh : HasFDerivAt f (T.jet π ω) ((0:ℝ) • a) := by
    rw [zero_smul]
    exact hf.hasFDerivAt
  exact hh.comp_hasDerivAt _ h

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem line_bound (a : L) :
    ∃ D : ℝ, ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ ω, ‖t⁻¹ • T.log π (e.exp (t • a)) ω‖ ≤ D := by
  obtain ⟨C,-,h⟩ := T.atlas.bound T.law T.out
  have lim : Tendsto (fun t : ℝ => t • a) (𝓝[≠] 0) (𝓝 0) := by
    have c : Continuous (fun t : ℝ => t • a) := continuous_id.smul continuous_const
    have hh := c.tendsto 0
    rw [zero_smul] at hh
    exact hh.mono_left nhdsWithin_le_nhds
  refine ⟨C * ‖a‖,?_⟩
  filter_upwards [lim.eventually (closedBall_mem_nhds _ T.atlas.pos),
    self_mem_nhdsWithin] with t ht ht'
  intro ω
  have hn : ‖t‖ ≠ 0 := norm_ne_zero_iff.mpr ht'
  have hb : ‖t • a‖ ≤ T.atlas.radius := by
    simpa only [mem_closedBall,dist_zero_right] using ht
  obtain ⟨p,hp⟩ := T.formula π ω
  rw [hp _ hb,norm_smul,norm_inv]
  refine (mul_le_mul_of_nonneg_left (h p _ hb) (by positivity : 0 ≤ ‖t‖⁻¹)).trans_eq ?_
  rw [norm_smul,← mul_assoc, mul_right_comm,← mul_assoc,inv_mul_cancel₀ hn,one_mul,mul_comm]

variable [MeasurableSpace Ω] [BorelSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (inv : (T.motion π).Invariant μ)

theorem line_rate (a : L) : Rate μ (fun t : ℝ => T.log π (e.exp (t • a))) (fun _ => 0)
    (fun ω => T.jet π ω a) := by
  refine ⟨ae_of_all _ (fun ω => ?_),.const _,?_⟩
  · rw [zero_smul,e.zero,T.log_zero]
  · simp only [sub_zero]
    refine compact_dominated μ
      (fun t => continuous_const.smul (T.slice_cont π _)) (T.jet_slice π _) (T.line_bound π _) ?_
    intro ω
    simpa only [zero_add,zero_smul,e.zero,T.log_zero,sub_zero] using
      (T.line_derivative π a ω).tendsto_slope_zero

theorem velocity [FiniteDimensional ℝ M] :
    ∃ θ : L →ₗ[ℝ] Values M (Hilbert μ),
      (T.data π inv).Velocity e θ ∧ ∀ a, PolyMoments μ (rep (θ a)) := by
  obtain ⟨θ,hθ⟩ := T.field π μ
  exact ⟨θ,fun a => (T.line_rate π (μ := μ) a).congr (fun _ => ae_eq_refl _)
    (ae_eq_refl _) (hθ a).1,fun a => (hθ a).2⟩

end Family

end QINilpotent.PaperI.Hull
