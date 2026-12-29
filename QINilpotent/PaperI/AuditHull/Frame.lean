module

public import QINilpotent.PaperI.HullPatch.Atlas

/-! Left logarithmic velocities and their iterated derivatives in left frames. Coordinates are translated at each base point, so all bounds apply globally. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Metric
open scoped ContDiff
variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    {L M : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M}


noncomputable def increment (e : ExpChart G L) (d : ExpChart H M) (f : G → H)
    (x : G) (v : L) := d.exp.symm ((f x)⁻¹ * f (x * e.exp v))

/-- The order zero value is the whole Lie algebra map giving the velocity.
At every recursion we differentiate by a left invariant vector field. -/
noncomputable def frame (e : ExpChart G L) (d : ExpChart H M) (f : G → H) :
    (n : ℕ) → (Fin n → L) → G → L →L[ℝ] M
  | 0, _, x => fderiv ℝ (increment e d f x) 0
  | n+1, w, x => fderiv ℝ (fun t => frame e d f n (Fin.tail w) (x * e.exp t)) 0 (w 0)

noncomputable def localFrame (e : ExpChart G L) (d : ExpChart H M) (u : L → M) :
    (n : ℕ) → (Fin n → L) → L → L →L[ℝ] M
  | 0, _, y => fderiv ℝ (fun t => d.product (-u y,u (e.product (y,t)))) 0
  | n+1, w, y => fderiv ℝ (fun t => localFrame e d u n (Fin.tail w) (e.product (y,t))) 0 (w 0)

theorem frame_eq (e : ExpChart G L) (d : ExpChart H M) (f : G → H) (x : G)
    (n : ℕ) (w : Fin n → L) (v : L) :
    frame e d f n w (x * e.exp v) = localFrame e d (increment e d f x) n w v := by
  induction n generalizing v with
  | zero =>
    rw [frame,localFrame]
    congr 1
    ext t
    simp [increment,ExpChart.product,d.neg,mul_assoc]
  | succ n ih =>
    rw [frame,localFrame]
    have h (t) := ih (Fin.tail w) (e.product (v,t))
    simp only [ExpChart.product,e.exp.apply_symm_apply,← mul_assoc] at h
    exact congrArg (fun u : L → L →L[ℝ] M => fderiv ℝ u 0 (w 0)) (funext h)

theorem localFrame_congr (law : smoothLaw e) (d : ExpChart H M)
    {u g : L → M} {x : L} (h : u =ᶠ[𝓝 x] g) (n : ℕ) (w : Fin n → L) :
    localFrame e d u n w x = localFrame e d g n w x := by
  have t (v : L) : Tendsto (fun z : L => e.product (v,z)) (𝓝 0) (𝓝 v) := by
    have q := (law.continuous.comp (continuous_const.prodMk continuous_id)).tendsto (x := 0)
      (f := fun z : L => e.product (v,z))
    simpa only [ExpChart.product,e.zero,mul_one,e.exp.symm_apply_apply] using q
  induction n generalizing x with
  | zero =>
    rw [localFrame,localFrame,h.eq_of_nhds]
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [h.comp_tendsto (t x)] with z hz
    exact congrArg (fun a => d.product (-g x,a)) hz
  | succ n ih =>
    rw [localFrame,localFrame]
    have k : (fun z : L => localFrame e d u n (Fin.tail w) (e.product (x,z))) =ᶠ[𝓝 0]
        fun z : L => localFrame e d g n (Fin.tail w) (e.product (x,z)) := by
      filter_upwards [(t x).eventually h.eventually_nhds] with z hz
      exact ih hz _
    rw [k.fderiv_eq]

end QINilpotent.PaperI.Hull
