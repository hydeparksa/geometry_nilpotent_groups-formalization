module

public import QINilpotent.PaperI.ExampleJets.Chain
public import QINilpotent.PaperI.ExampleJets.Proper

/-! Integrating along one exponential segment. The triangular formula for the vertical speed controls the difference of two maps by their frames. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Heis
open Module Set Filter Topology
open scoped ContDiff
open Paths
open scoped NNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem along_unit {a : ℝ → E} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s ∈ Icc (0:ℝ) 1, ∃ d, HasDerivAt a d s ∧ ‖d‖ ≤ C)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ‖a t - a 0‖ ≤ C := by
  have he := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (f := a) (fun s hs => (h s hs).choose_spec.1.differentiableAt)
    (C := C) (fun s hs => by
      obtain ⟨d,h₁,h₂⟩ := h s hs
      rwa [h₁.deriv]) (left_mem_Icc.mpr zero_le_one) ht
  rw [sub_zero,Real.norm_of_nonneg ht.1] at he
  exact he.trans (mul_le_of_le_one_right hC ht.2)

variable {u v : H → H} {B C : H → FrameMap}

theorem Frame.line (h : Frame u B) (x : V) (s : ℝ) :
    Speed e (fun t : ℝ => u (e.exp (t • x))) s (B (e.exp (s • x)) x) := by
  simpa only [one_mul,Function.comp_def] using h.speed (Speed.line e 1 x s)

theorem Frame.estimate (h : Frame u B) (k : Frame v C) (h0 : u 1 = 1) (k0 : v 1 = 1)
    {a b : ℝ} (ha : Jets 0 a (fun x => B x-C x)) (hb : Jets 0 b B) (hc : Jets 0 b C)
    (x : V) :
    ‖H.coord (u (e.exp x)) - H.coord (v (e.exp x))‖ ≤ (‖x‖+2*b*‖x‖^2)*a := by
  let g : ℝ → H := fun s => e.exp (s • x)
  have he : g 0 = 1 := by simp [g,e.zero]
  have hu (s : ℝ) := speed_iff.mp (h.line x s)
  have hv (s : ℝ) := speed_iff.mp (k.line x s)
  have A := ha.nonneg
  have B' := hb.nonneg
  have diff (s : ℝ) : ‖B (g s) x-C (g s) x‖ ≤ a*‖x‖ :=
    ((B (g s)-C (g s)).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (ha.value _) (norm_nonneg _))
  have bound (s : ℝ) : ‖B (g s) x‖ ≤ b*‖x‖ :=
    ((B (g s)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hb.value _) (norm_nonneg _))
  have bound' (s : ℝ) : ‖C (g s) x‖ ≤ b*‖x‖ :=
    ((C (g s)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hc.value _) (norm_nonneg _))
  have y (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : |(u (g t)).y| ≤ b*‖x‖ := by
    have d := along_unit (a := fun r => (u (g r)).y) (mul_nonneg B' (norm_nonneg x))
      (fun s _ => ⟨_,(hu s).2.1,by
        rw [Real.norm_eq_abs]
        exact (coords _).2.1.trans (bound s)⟩) ht
    simpa [he,h0] using d
  have dy (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : |(u (g t)).y - (v (g t)).y| ≤ a*‖x‖ := by
    have d := along_unit (a := fun r => (u (g r)).y-(v (g r)).y) (mul_nonneg A (norm_nonneg x))
      (fun s _ => ⟨_,((hu s).2.1.sub (hv s).2.1),by
        rw [Real.norm_eq_abs]
        exact (coords (B (g s) x-C (g s) x)).2.1.trans (diff s)⟩) ht
    simpa [he,h0,k0] using d
  have d := along_unit (a := fun s => H.coord (u (g s)) - H.coord (v (g s)))
    (show 0 ≤ (‖x‖+2*b*‖x‖^2)*a by positivity)
  have hd (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      ‖transport (u (g s)).y (B (g s) x)-transport (v (g s)).y (C (g s) x)‖ ≤
        (‖x‖+2*b*‖x‖^2)*a := by
    rw [transport_apply,transport_apply,Prod.norm_def,max_le_iff]
    refine ⟨(norm_fst_le (B (g s) x-C (g s) x)).trans ((diff s).trans ?_),?_⟩
    · nlinarith [show 0 ≤ 2*b*‖x‖^2*a by positivity]
    change ‖((B (g s) x).2-_)-((C (g s) x).2-_)‖ ≤ _
    rw [Real.norm_eq_abs,sub_sub_sub_comm]
    have eq (p q r t : ℝ) : p*r-q*t = p*(r-t)+(p-q)*t := by ring
    rw [eq]
    refine (abs_sub _ _).trans ((add_le_add_right (abs_add_le _ _) _).trans ?_)
    rw [abs_mul,abs_mul]
    have ds := coords (B (g s) x-C (g s) x)
    refine (add_le_add (ds.2.2.trans (diff s)) (add_le_add
      (mul_le_mul (y s hs) (ds.1.trans (diff s)) (abs_nonneg _) (by positivity))
      (mul_le_mul (dy s hs) ((coords _).1.trans (bound' s)) (abs_nonneg _) (by positivity)))).trans ?_
    exact le_of_eq (by ring)
  specialize d (fun s hs =>
    ⟨_,(speed_coord.mp (h.line x s)).sub (speed_coord.mp (k.line x s)),hd s hs⟩)
    (right_mem_Icc.mpr zero_le_one)
  simp only [he,h0,k0,sub_self,sub_zero] at d
  simpa [g] using d


end QINilpotent.PaperI.Examples.Heis
