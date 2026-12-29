module

public import QINilpotent.Common.ManifoldVelocity.Smooth

/-! A product adds velocities after conjugating the first by the second factor. -/
@[expose] public section
namespace QINilpotent.SmoothExp
open Filter Topology Set Module
open scoped ContDiff
open scoped Manifold
open Bundle Manifold Metric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G]
variable {x : F} {f h : F → G} {u : F → E}
variable {A B : F →L[ℝ] E}

namespace Origin
variable (o : Origin E G)

theorem vel_mul (a : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f x)
    (b : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ h x) :
    o.vel (fun z => f z * h z) x =
      (o.adj (h x)).comp (o.vel f x) + o.vel h x := by
  have t := ((o.based_vel a).conj (h x)).mul (o.based_vel b)
  have e : (fun z => (h x)⁻¹ * ((f x)⁻¹ * f z) * h x * ((h x)⁻¹ * h z)) =
      (fun z => (f x * h x)⁻¹ * (f z * h z)) := by
    funext z
    simp [mul_assoc]
  rw [e] at t
  exact t.has.fderiv

theorem vel_square (a : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f x) :
    o.vel (fun z => f z * f z) x = (o.adj (f x) + 1).comp (o.vel f x) := by
  rw [o.vel_mul a a]
  rfl

omit [LieGroup 𝓘(ℝ,E) ∞ G] in
theorem vel_left (g : G) : o.vel (fun z => g * f z) x = o.vel f x := by
  simp [vel,mul_assoc]

theorem vel_power (n : ℕ) :
    o.vel (fun z => o.point z ^ n) 0 = (n:ℝ) • (1 : E →L[ℝ] E) := by
  induction n with
  | zero => simp [vel]
  | succ n ih =>
    have b : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun z => o.point z ^ n) 0 := by
      clear ih
      induction n with
      | zero => simp only [pow_zero]; exact contMDiffAt_const
      | succ n t => simp only [pow_succ]; exact t.mul o.at_zero
    simp only [pow_succ]
    rw [o.vel_mul b o.at_zero,o.zero,o.adj_one,ih,o.vel_point,Nat.cast_succ,add_smul,one_smul]
    rfl

end Origin

end QINilpotent.SmoothExp
