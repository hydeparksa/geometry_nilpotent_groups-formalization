module

public import QINilpotent.PaperI.ExteriorWeak.Frame

/-! A weak curl given by continuous derivatives after testing on
the fourth-moment graph. All vector-valued fields are continuous. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open Cuts Mark Scaling Areas Transfer
open scoped RealInnerProductSpace
universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)} {R : FourthAction S}
    {X Y : L} {u : Fourth μ} {d : L →ₗ[ℝ] Fourth μ}
variable {V W Z V' W' Z' : G → Hilbert μ} {f g : G → ℝ}

structure ScalarLine (e : ExpChart G L) (X : L) (V : G → Hilbert μ)
    (u : Fourth μ) (f : G → ℝ) : Prop where
  cont : Continuous f
  line : ∀ g, HasDerivAt (fun t : ℝ => ⟪V (g * e.exp (t • X)),embed u⟫) (f g) 0

structure Curl (e : ExpChart G L) (R : FourthAction S) (X Y : L)
    (V W Z : G → Hilbert μ) : Prop where
  v : Continuous V
  w : Continuous W
  z : Continuous Z
  weak : ∀ u d, R.Graph e u d → ∃ f g, ScalarLine e X V u f ∧ ScalarLine e Y W u g ∧
    ∀ y, f y - g y = ⟪Z y,embed u⟫

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G]

theorem ScalarLine.add (h : ScalarLine e X V u f) (j : ScalarLine e X W u g) :
    ScalarLine e X (V+W) u (f+g) := by
  refine ⟨h.cont.add j.cont,fun y => ?_⟩
  simp only [Pi.add_apply,inner_add_left]
  exact (h.line y).fun_add (j.line y)

theorem ScalarLine.scale (h : ScalarLine e X V u f) (a : ℝ) :
    ScalarLine e X (a • V) u (a • f) := by
  refine ⟨h.cont.const_smul a,fun y => ?_⟩
  simp only [Pi.smul_apply,real_inner_smul_left,smul_eq_mul]
  exact (h.line y).const_mul a

theorem ScalarLine.direct (u : Fourth μ) (hz : Continuous Z)
    (h : ∀ y, HasDerivAt (fun t : ℝ => V (y * e.exp (t • X))) (Z y) 0) :
    ScalarLine e X V u (fun y => ⟪Z y,embed u⟫) := by
  refine ⟨hz.inner continuous_const,fun y => ?_⟩
  simpa only [inner_zero_right,zero_add] using
    (h y).inner ℝ (hasDerivAt_const (0:ℝ) (embed u))

namespace Curl

theorem add (h : Curl e R X Y V W Z) (j : Curl e R X Y V' W' Z') :
    Curl e R X Y (V+V') (W+W') (Z+Z') := by
  refine ⟨h.v.add j.v,h.w.add j.w,h.z.add j.z,fun u d hd => ?_⟩
  obtain ⟨p,q,hp,hq,h₀⟩ := h.weak _ _ hd
  obtain ⟨r,s,hr,hs,h₁⟩ := j.weak _ _ hd
  refine ⟨_,_,hp.add hr,hq.add hs,fun y => ?_⟩
  simp only [Pi.add_apply,inner_add_left,← h₀,← h₁]
  abel

theorem scale (h : Curl e R X Y V W Z) (a : ℝ) :
    Curl e R X Y (a • V) (a • W) (a • Z) := by
  refine ⟨h.v.const_smul a,h.w.const_smul a,h.z.const_smul a,fun u d hd => ?_⟩
  obtain ⟨p,q,hp,hq,h₀⟩ := h.weak _ _ hd
  refine ⟨_,_,hp.scale a,hq.scale a,fun y => ?_⟩
  simp only [Pi.smul_apply,real_inner_smul_left,smul_eq_mul,← h₀,mul_sub]

theorem direct (hv : Continuous V) (hw : Continuous W)
    (hu : Continuous V') (hz : Continuous W')
    (h : ∀ y, HasDerivAt (fun t : ℝ => V (y * e.exp (t • X))) (V' y) 0)
    (j : ∀ y, HasDerivAt (fun t : ℝ => W (y * e.exp (t • Y))) (W' y) 0) :
    Curl e R X Y V W (V' - W') := by
  refine ⟨hv,hw,hu.sub hz,fun u _ _ =>
    ⟨_,_,ScalarLine.direct u hu h,ScalarLine.direct u hz j,fun y => ?_⟩⟩
  rw [Pi.sub_apply,inner_sub_left]

theorem zero : Curl e R X Y 0 0 0 := by
  have h := direct (e := e) (R := R) (X := X) (Y := Y)
    (V := 0) (W := 0) (V' := 0) (W' := 0)
    continuous_const continuous_const continuous_const continuous_const
    (fun _ => hasDerivAt_const _ _) (fun _ => hasDerivAt_const _ _)
  rwa [sub_zero] at h

theorem sum {ι : Type*} (s : Finset ι) {V W Z : ι → G → Hilbert μ}
    (h : ∀ i, Curl e R X Y (V i) (W i) (Z i)) :
    Curl e R X Y (∑ i ∈ s, V i) (∑ i ∈ s, W i) (∑ i ∈ s, Z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (e := e) (R := R) (X := X) (Y := Y))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha,Finset.sum_insert ha]
    exact (h a).add ih

end Curl

end Exterior

end QINilpotent.PaperI
