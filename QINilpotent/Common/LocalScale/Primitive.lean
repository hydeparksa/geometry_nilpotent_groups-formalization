module

public import QINilpotent.Common.LocalScale.Closed

/-! Integrating a closed coframe in a ball, with the primitive fixed at zero. Its smoothness follows directly from that of the coframe. -/
@[expose] public section
namespace QINilpotent.LocalScale
open Module Set Filter Topology Metric
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {K : E → E →L[ℝ] E}

theorem smooth_primitive {L : E → E}
    (der : ∀ᶠ z in 𝓝 0, HasFDerivAt L (K z) z)
    (reg : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ K z) :
    ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ L z := by
  filter_upwards [der.eventually_nhds,reg] with z d r
  apply contDiffAt_infty.mpr
  intro n
  have t : ContDiffAt ℝ (n + 1 : ℕ∞ω) L z :=
    contDiffAt_succ_iff_hasFDerivAt.mpr ⟨K,⟨_,d,fun _ h => h⟩,contDiffAt_infty.mp r n⟩
  exact t.of_le (by exact le_self_add)

theorem agree {g h : E → E} (zero : g 0 = h 0)
    (d : ∀ᶠ z in 𝓝 0, HasFDerivAt g (K z) z ∧ HasFDerivAt h (K z) z) :
    ∀ᶠ z in 𝓝 0, g z = h z := by
  obtain ⟨r,hr,m⟩ := eventually_nhds_iff_ball.mp d
  have dg : DifferentiableOn ℝ g (ball 0 r) :=
    fun z hz => (m z hz).1.differentiableAt.differentiableWithinAt
  have dh : DifferentiableOn ℝ h (ball 0 r) :=
    fun z hz => (m z hz).2.differentiableAt.differentiableWithinAt
  refine eventually_nhds_iff_ball.mpr ⟨r,hr,fun z hz =>
    (convex_ball (0:E) r).eqOn_of_fderivWithin_eq dg dh isOpen_ball.uniqueDiffOn
      ?_ (mem_ball_self hr) zero hz⟩
  intro z hz
  rw [fderivWithin_of_isOpen isOpen_ball hz, fderivWithin_of_isOpen isOpen_ball hz,
    (m z hz).1.fderiv,(m z hz).2.fderiv]

theorem primitive_scale {L : E → E} (zero : L 0 = 0)
    (der : ∀ᶠ z in 𝓝 0, HasFDerivAt L (K z) z)
    (f0 : f 0 = 0) (sm : ContDiffAt ℝ ∞ f 0)
    (scale : ∀ᶠ z in 𝓝 0, (K (f z)).comp (fderiv ℝ f z) = (2:ℝ) • K z) :
    ∀ᶠ z in 𝓝 0, L (f z) = (2:ℝ) • L z := by
  have tf : Tendsto f (𝓝 0) (𝓝 0) := by simpa only [f0] using sm.continuousAt.tendsto
  have sm' : ContDiffAt ℝ 1 f 0 := sm.of_le (by simp)
  apply agree (g := L ∘ f) (h := (2:ℝ) • L) (K := fun z => (2:ℝ) • K z)
  · simp [f0,zero]
  filter_upwards [der,tf.eventually der,sm'.eventually (by simp),scale] with z dz dt h t
  refine ⟨?_,dz.const_smul _⟩
  rw [← t]
  exact dt.comp z (h.differentiableAt (by simp)).hasFDerivAt

theorem primitive [FiniteDimensional ℝ E]
    (reg : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ K z)
    (sym : ∀ᶠ z in 𝓝 0, ∀ x y, fderiv ℝ K z x y = fderiv ℝ K z y x) :
    ∃ L : E → E, L 0 = 0 ∧ ∀ᶠ z in 𝓝 0, HasFDerivAt L (K z) z := by
  let _ := FiniteDimensional.completeSpace ℝ E
  obtain ⟨r,hr,h⟩ := eventually_nhds_iff_ball.mp (reg.and sym)
  have d : DifferentiableOn ℝ K (ball 0 r) :=
    fun z hz => ((h z hz).1.differentiableAt (by simp)).differentiableWithinAt
  obtain ⟨L,hd⟩ := (convex_ball (0:E) r).exists_forall_hasFDerivAt_of_fderiv_symmetric
    isOpen_ball d (fun z hz => (h z hz).2)
  exact ⟨fun z => L z - L 0,sub_self _,
    eventually_nhds_iff_ball.mpr ⟨r,hr,fun z hz => (hd z hz).sub_const _⟩⟩

end QINilpotent.LocalScale
