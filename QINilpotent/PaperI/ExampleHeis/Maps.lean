module

public import QINilpotent.PaperI.ExampleHeis.Scale

/-! Smooth maps and their left differentials in raw coordinates. Lower differential bounds become metric lower bounds by integration on the inverse. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Heis
open Module Set Filter Topology
open scoped ContDiff
open Paths

def Smooth (u : H → H) := ContDiff ℝ ∞ (fun v => H.coord (u (H.coord.symm v)))

theorem Smooth.cont {u : H → H} (hu : Smooth u) : Continuous u :=
  H.chart.symm.continuous.comp (hu.continuous.comp H.chart.continuous)

theorem Smooth.comp {u v : H → H} (hu : Smooth u) (hv : Smooth v) : Smooth (u ∘ v) :=
  by
    have h := ContDiff.comp hu hv
    exact h

theorem Smooth.left (g : H) : Smooth (fun x => g*x) := by
  simp only [Smooth,H.coord,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk,H.mul_x,H.mul_y,H.mul_z]
  fun_prop

theorem Smooth.scale (r : ℝ) : Smooth (Heis.scale r) := by
  simp only [Smooth,H.coord,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk,scale_x,scale_y,scale_z]
  fun_prop

theorem smooth_iff (u : H → H) : Smooth u ↔ ContDiff ℝ ∞ (fun v => e.exp.symm (u (e.exp v))) := by
  have hc : ContDiff ℝ ∞ (fun v => H.coord (e.exp v)) := by
    change ContDiff ℝ ∞ (fun v : V => (v.1,v.2-v.1.1*v.1.2/2))
    fun_prop
  have hd : ContDiff ℝ ∞ (fun v => e.exp.symm (H.coord.symm v)) := by
    change ContDiff ℝ ∞ (fun v : V => (v.1,v.2+v.1.1*v.1.2/2))
    fun_prop
  constructor
  · intro hu
    exact hd.comp (ContDiff.comp hu hc)
  intro hu
  simpa only [Smooth,Function.comp_def,e.exp.apply_symm_apply] using hc.comp (hu.comp hd)

theorem smooth_speed {u : H → H} (hu : Smooth u) {a : ℝ → H} {t : ℝ} {v : V}
    (h : Speed e a t v) : ∃ w, Speed e (u ∘ a) t w := by
  obtain ⟨hx,hy,hz⟩ := speed_iff.mp h
  have ha : HasDerivAt (fun s => H.coord (a s)) (v.1,v.2-(a t).y*v.1.1) t :=
    (hx.prodMk hy).prodMk hz
  obtain ⟨w,hw⟩ : ∃ w, HasDerivAt (fun s => H.coord (u (a s))) w t :=
    ⟨_,((ContDiff.differentiable hu (by simp) _).hasFDerivAt.comp_hasDerivAt t ha)⟩
  refine ⟨(w.1,w.2+(u (a t)).y*w.1.1),speed_iff.mpr ⟨hw.fst.fst,hw.fst.snd,?_⟩⟩
  simp only [Function.comp_apply,add_sub_cancel_right]
  exact hw.snd

theorem bi {u : H ≃ H} {K : ℝ} (hu : Smooth u) (hi : Smooth u.symm) (hk : 1 ≤ K)
    (bound : ∀ (a : ℝ → H) t v, Speed e a t v → ∃ w, Speed e (u ∘ a) t w ∧
      ‖w‖ ≤ K*‖v‖ ∧ ‖v‖ ≤ K*‖w‖) : Bi e u K := by
  refine Paths.bi e smooth hk hu.cont hi.cont
    (fun a t v h => (bound _ _ _ h).imp fun _ hw => ⟨hw.1,hw.2.1⟩) ?_
    u.symm_apply_apply u.apply_symm_apply
  intro a t v h
  obtain ⟨w,hw⟩ := smooth_speed hi h
  obtain ⟨v',h',_,he⟩ := bound _ _ _ hw
  have hd : Speed e a t v' := by simpa [Function.comp_def] using h'
  rw [h.unique hd]
  exact ⟨w,hw,he⟩

end QINilpotent.PaperI.Examples.Heis
