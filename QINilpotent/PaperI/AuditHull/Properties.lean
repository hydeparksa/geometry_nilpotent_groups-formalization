module

public import QINilpotent.PaperI.AuditHull.Smooth

/-! The common atlas gives smoothness and one bound per order on all samples, base points and unit directions. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Metric
open scoped ContDiff
variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    {L M : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M}


def SmoothSample (e : ExpChart G L) (d : ExpChart H M) (f : G → H) :=
  ContDiff ℝ ∞ (fun v => d.exp.symm (f (e.exp v)))

def UniformFrames {Ω : Type*} (e : ExpChart G L) (d : ExpChart H M) (f : Ω → G → H) :=
  ∀ n : ℕ, ∃ C : ℝ, ∀ (o : Ω) (x : G) (w : Fin n → L), ‖w‖ ≤ 1 →
    ‖frame e d (f o) n w x‖ ≤ C

variable {A : Atlas L M} {f : G → H} (law : smoothLaw e) (out : smoothLaw d)

theorem Atlas.Fits.germ (q : A.Fits e d f) (x : G) :
    ∃ p : A.Param, increment e d f x =ᶠ[𝓝 0] value e d p := by
  obtain ⟨p,h⟩ := q x
  refine ⟨p,?_⟩
  filter_upwards [closedBall_mem_nhds (0:L) A.pos] with z hz
  exact h z (by simpa only [mem_closedBall,dist_zero_right] using hz)

include law out

theorem Atlas.Fits.smooth_sample (q : A.Fits e d f) : SmoothSample e d f := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  let v (z : L) := e.product (-x,z)
  have s : ContDiff ℝ ∞ v := ContDiff.comp (g := e.product) law (contDiff_const.neg.prodMk contDiff_id)
  have t := s.continuous.tendsto x
  rw [show v x = 0 by simp [v,ExpChart.product,e.neg,log_one]] at t
  obtain ⟨p,h⟩ := q.germ (e.exp x)
  have z : ContDiff ℝ ∞ (fun y => d.product (d.exp.symm (f (e.exp x)),value e d p (v y))) :=
    ContDiff.comp (g := d.product) out (contDiff_const.prodMk ((Atlas.smooth law out p).comp s))
  refine z.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [h.comp_tendsto t] with y hy
  change increment e d f (e.exp x) (v y) = value e d p (v y) at hy
  rw [← hy]
  simp [increment,v,ExpChart.product,e.neg]

theorem Atlas.uniform_frames {Ω : Type*} (A : Atlas L M) (F : Ω → G → H)
    (q : ∀ o, A.Fits e d (F o)) : UniformFrames e d F := by
  intro n
  obtain ⟨C,c⟩ := A.left_bounds law out n
  refine ⟨C,fun o x w m => ?_⟩
  obtain ⟨p,h⟩ := (q o).germ x
  have t := frame_eq e d (F o) x n w 0
  rw [e.zero,mul_one,localFrame_congr law d h] at t
  rw [t]
  exact c p w m

end QINilpotent.PaperI.Hull
