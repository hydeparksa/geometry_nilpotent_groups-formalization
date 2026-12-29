module

public import QINilpotent.PaperI.ExampleMetric.Speed

/-! A uniform bound on the differential in left frames gives a global Lipschitz bound in the ordinary metric. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Paths
open Module Set Filter Topology
open scoped ContDiff

open Geometry PaperII.Weak Metric
variable {G L : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    (e : ExpChart G L) {x y : G} {r s : ℝ}

def Lip (f : G → G) (K : ℝ) :=
  ∀ x y, length e ((f x)⁻¹ * f y) ≤ K * length e (x⁻¹*y)

structure Bi (f : G → G) (K : ℝ) : Prop where
  unit : 1 ≤ K
  upper : Lip e f K
  lower : ∀ x y, length e (x⁻¹*y) ≤ K * length e ((f x)⁻¹ * f y)
  surj : Function.Surjective f

def BoundedFrame (f : G → G) (K : ℝ) := ∀ (γ : ℝ → G) t v,
  Speed e γ t v → ∃ w, Speed e (f ∘ γ) t w ∧ ‖w‖ ≤ K*‖v‖

variable [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    (law : smoothLaw e)

include law

theorem lipschitz {f : G → G} {K : ℝ} (hc : Continuous f) (hK : 0 < K)
    (hf : BoundedFrame e f K) : Lip e f K := by
  have line (g : G) (v : L) : length e ((f g)⁻¹ * f (g * e.exp v)) ≤ K*‖v‖ := by
    simpa [e.zero] using variation e law
      (hc.comp (continuous_const.mul (e.exp.continuous.comp (continuous_id.smul continuous_const))))
      (fun t => hf _ t _ (Speed.line e g v t))
  intro x y
  rw [← div_le_iff₀' hK,le_length]
  intro s hs
  rw [div_le_iff₀' hK]
  suffices ∀ z r, Polygon e LinearMap.id z r →
      length e ((f x)⁻¹ * f (x*z)) ≤ K*r by
    simpa only [mul_inv_cancel_left] using this _ _ hs
  intro z r hr
  induction hr with
  | start => simp
  | @step z r w v ih =>
    rw [← mul_assoc,LinearMap.id_apply,mul_add]
    have b := length_mul e ((f x)⁻¹ * f (x*z)) ((f (x*z))⁻¹ * f (x*z*e.exp v))
    rw [mul_assoc,mul_inv_cancel_left] at b
    exact b.trans (add_le_add ih (line (x*z) v))

theorem bi {f g : G → G} {K : ℝ} (hK : 1 ≤ K)
    (hf : Continuous f) (hg : Continuous g) (f₀ : BoundedFrame e f K) (g₀ : BoundedFrame e g K)
    (left : Function.LeftInverse g f) (right : Function.RightInverse g f) : Bi e f K := by
  have k := zero_lt_one.trans_le hK
  refine ⟨hK,lipschitz e law hf k f₀,?_,right.surjective⟩
  intro x y
  simpa only [left x,left y] using lipschitz e law hg k g₀ (f x) (f y)

theorem Bi.metric {f : G → G} {K : ℝ} (h : Bi e f K) :
    let _ := Paths.metric e law
    LipschitzWith K.toNNReal f ∧ AntilipschitzWith K.toNNReal f := by
  let _ := Paths.metric e law
  have hp := zero_le_one.trans h.unit
  exact ⟨LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.coe_toNNReal _ hp]; exact h.upper x y,
    AntilipschitzWith.of_le_mul_dist fun x y => by
    rw [Real.coe_toNNReal _ hp]; exact h.lower x y⟩

end QINilpotent.PaperI.Examples.Paths
