module

public import QINilpotent.Common.LocalOneParameter.Dyadic

/-! The dyadic continuation is smooth and satisfies the squaring identity on the whole vector space. -/
@[expose] public section
namespace QINilpotent.SmoothExp
open Module Set Filter Topology Metric
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G]
    {f : E → G}

namespace Dyadic

theorem smooth_power {x : E} (h : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f x) (m : ℕ) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun z => f z ^ m) x := by
  induction m with
  | zero => simp only [pow_zero]; exact contMDiffAt_const
  | succ m ih => simp only [pow_succ]; exact ih.mul h

theorem extend (reg : ∀ᶠ z in 𝓝 0, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f z)
    (sq : ∀ᶠ z in 𝓝 0, f ((2:ℝ) • z) = f z * f z) :
    ∃ F : E → G, F =ᶠ[𝓝 0] f ∧ ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ F ∧
      ∀ z, F ((2:ℝ) • z) = F z * F z := by
  obtain ⟨r,hr,h⟩ := eventually_nhds_iff_ball.mp (reg.and sq)
  obtain ⟨F,u⟩ := continuation (r := r) (f := f) (fun z hz => (h z hz).2) hr
  refine ⟨F,?_,?_,?_⟩
  · filter_upwards [ball_mem_nhds (0:E) hr] with x hx
    simpa only [stage,shrink_zero,pow_zero,pow_one] using
      u 0 x (by rw [shrink_zero]; exact hx)
  · intro x
    obtain ⟨n,hn⟩ := ((tends x).eventually (ball_mem_nhds _ hr)).exists
    have d : ContDiff ℝ ∞ (shrink n : E → E) := contDiff_const.smul contDiff_id
    have t : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (stage f n) x :=
      smooth_power ((h _ hn).1.comp x d.contDiffAt.contMDiffAt) _
    apply t.congr_of_eventuallyEq
    exact (d.continuous.continuousAt.eventually (isOpen_ball.eventually_mem hn)).mono
      (fun z hz => u n z hz)
  intro x
  obtain ⟨n,hn⟩ := ((tends x).eventually (ball_mem_nhds _ hr)).exists
  rw [u n x hn,u (n+1) _ (by rw [shrink_twice]; exact hn),stage,stage,
    shrink_twice,pow_succ,pow_mul,pow_two]

end Dyadic

end QINilpotent.SmoothExp
