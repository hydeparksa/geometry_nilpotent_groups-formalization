module

public import QINilpotent.PaperI.AuditExamples.Regular
public import QINilpotent.PaperI.AuditHull.Properties

/-! The jets used in the contact examples agree with iterated left derivatives of the logarithmic velocity. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Heis
open Module Set
open Filter Topology MeasureTheory Cuts Mark PaperII.Weak Scaling Hull Paths
open scoped RealInnerProductSpace ENNReal NNReal

open scoped ContDiff

theorem derivative_at_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : V → E} {A : V →L[ℝ] E} (h : ContDiff ℝ ∞ u)
    (k : ∀ v, HasDerivAt (fun t : ℝ => u (t • v)) (A v) 0) : fderiv ℝ u 0 = A := by
  apply ContinuousLinearMap.ext
  intro v
  have ha := (hasDerivAt_id' (0 : ℝ)).smul_const v
  rw [one_smul] at ha
  have hu := (h.differentiable (by simp) ((0:ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 ha
  simpa only [zero_smul] using hu.unique (k v)

theorem Field.exp_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : H → E} (h : Field f) (g : H) :
    fderiv ℝ (fun t => f (g * e.exp t)) 0 = D f g := by
  apply derivative_at_zero _ (h.deriv g)
  have hc : ContDiff ℝ ∞ (fun v => H.coord (e.exp v)) := by
    change ContDiff ℝ ∞ (fun v : V => (v.1,v.2-v.1.1*v.1.2/2))
    fun_prop
  have hu := ContDiff.comp (h.comp (Smooth.left g)) hc
  exact hu

theorem Frame.frame_zero {u : H → H} {B : H → FrameMap} (h : Frame u B)
    (w : Fin 0 → V) : Hull.frame e e u 0 w = B := by
  funext g
  rw [Hull.frame]
  refine derivative_at_zero ((smooth_iff _).mp ((Smooth.left (u g)⁻¹).comp
    (h.smooth.comp (Smooth.left g)))) ?_
  intro v
  simpa only [Speed,Function.comp_apply,increment,zero_smul,e.zero,mul_one] using
    h.speed (Speed.line e g v 0)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {T : System μ} (P : Family T) (hj : Measurable (Function.uncurry T.shift))

theorem Family.uniform (n m : ℕ) :
    ∃ C : ℝ, ∀ (o : Ω) (w : Fin n → V), ‖w‖ ≤ 1 →
      Field (Hull.frame e e (P.u o) n w) ∧ Jets m C (Hull.frame e e (P.u o) n w) := by
  induction n generalizing m with
  | zero =>
    obtain ⟨b,_,h⟩ := P.jets m
    refine ⟨b,fun o w _ => ?_⟩
    rw [(P.frame o).frame_zero w]
    exact ⟨(P.frame o).field,h o⟩
  | succ n ih =>
    obtain ⟨b,h⟩ := ih (m+1)
    refine ⟨2^m * b * 1,fun o w hw => ?_⟩
    have h₀ : ‖w 0‖ ≤ 1 := (norm_le_pi_norm _ _).trans hw
    have h₁ : ‖Fin.tail w‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
      (norm_le_pi_norm w i.succ).trans hw
    obtain ⟨F,J⟩ := h o _ h₁
    have eq : Hull.frame e e (P.u o) (n+1) w =
        fun g => D (Hull.frame e e (P.u o) n (Fin.tail w)) g (w 0) := by
      funext g
      rw [Hull.frame,F.exp_derivative]
    rw [eq]
    let B := ContinuousLinearMap.id ℝ (V →L[ℝ] FrameMap)
    have c : Contractive (E := V →L[ℝ] FrameMap) (F := V) (A := FrameMap) B := fun x y => x.le_opNorm y
    have a : Field (fun _ => w 0) := contDiff_const
    exact ⟨F.diff.bilinear a B,Jets.bilinear F.diff a (Jets.succ.mp J).2 (Jets.const m h₀) c⟩

noncomputable local instance : MetricSpace H := Paths.metric e smooth
local instance : IsIsometricSMul H H := Paths.left e smooth

theorem Family.hull_smooth (o : Ω) : SmoothSample e e ((P.hull hj).map o) :=
  (smooth_iff _).mp (P.frame o).smooth

theorem Family.hull_uniform : UniformFrames e e (P.hull hj).map := by
  intro n
  obtain ⟨C,h⟩ := P.uniform n 0
  exact ⟨C,fun o x w hw => (h o w hw).2.value x⟩

end QINilpotent.PaperI.Examples.Heis
