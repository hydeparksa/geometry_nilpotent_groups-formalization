module

public import QINilpotent.Common.LocalOneParameter.Linear

/-! Change coordinates near the origin by inverting the local map with identity derivative. This makes squaring into doubling. -/
@[expose] public section
namespace QINilpotent.SmoothExp
open Module Set Filter Topology Metric
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {f : E → G}
    {o : Origin E G} {g : E → G} {A : E →L[ℝ] E}

namespace Origin.Based

theorem congr {h : E → G} (a : o.Based f 0 A) (eq : h =ᶠ[𝓝 0] f) :
    o.Based h 0 A := by
  refine ⟨eq.eq_of_nhds.trans a.one,a.smooth.congr_of_eventuallyEq eq,
    a.has.congr_of_eventuallyEq ?_⟩
  exact eq.mono fun _ t => congrArg o.coord t

variable [FiniteDimensional ℝ E]

theorem inverse_germ (a : o.Based f 0 (ContinuousLinearMap.id ℝ E)) :
    ∃ r : E → E, r 0 = 0 ∧ HasFDerivAt r (ContinuousLinearMap.id ℝ E) 0 ∧
      (∀ᶠ z in 𝓝 0, r (o.coord (f z)) = z) ∧ (∀ᶠ z in 𝓝 0, o.coord (f (r z)) = z) := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let h := fun z => o.coord (f z)
  have hz : h 0 = 0 := by simp only [h,a.one,o.unit]
  let I := ContinuousLinearEquiv.refl ℝ E
  have t : HasStrictFDerivAt h I.toContinuousLinearMap 0 :=
    (o.smooth_coord a.smooth a.one).hasStrictFDerivAt a.has (by simp)
  let r := t.localInverse h I 0
  have left := t.eventually_left_inverse
  have right := t.eventually_right_inverse
  have d := t.to_localInverse.hasFDerivAt
  have z : r (h 0) = 0 := t.localInverse_apply_image
  rw [hz] at z right d
  exact ⟨r,z,d,left,right⟩

theorem coordinates (a : o.Based f 0 (ContinuousLinearMap.id ℝ E)) (b : o.Based g 0 A) :
    ∃ u : E → E, u 0 = 0 ∧ HasFDerivAt u A 0 ∧ (∀ᶠ z in 𝓝 0, f (u z) = g z) ∧
      ∃ s ∈ 𝓝 (0:E), InjOn f s := by
  obtain ⟨r,hz,der,left,right⟩ := a.inverse_germ
  let u := fun z => r (o.coord (g z))
  have uz : u 0 = 0 := by simp only [u,b.one,o.unit,hz]
  have dy : HasFDerivAt r (ContinuousLinearMap.id ℝ E) (o.coord (g 0)) := by
    rw [b.one,o.unit]; exact der
  have du : HasFDerivAt u A 0 := by
    have d := dy.comp 0 b.has
    exact d.congr_fderiv (by ext; rfl)
  have tu : Tendsto u (𝓝 0) (𝓝 0) := by simpa only [uz] using du.continuousAt.tendsto
  have tg : Tendsto (fun z => o.coord (g z)) (𝓝 0) (𝓝 0) := by
    simpa only [b.one,o.unit] using b.has.continuousAt.tendsto
  refine ⟨u,uz,du,?_,{z | r (o.coord (f z)) = z},left,?_⟩
  · filter_upwards [tu.eventually a.back,b.back,tg.eventually right] with z h k l
    change o.coord (f (u z)) = o.coord (g z) at l
    rw [← h,l,k]
  intro x hx y hy k
  exact (show r (o.coord (f x)) = x from hx).symm.trans
    ((congrArg (fun w => r (o.coord w)) k).trans hy)

end Origin.Based

end QINilpotent.SmoothExp
