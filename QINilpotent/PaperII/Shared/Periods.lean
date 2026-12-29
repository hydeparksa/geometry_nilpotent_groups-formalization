module

public import QINilpotent.Common.Exponential
public import Mathlib.Topology.MetricSpace.Bilipschitz
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.Tactic.Group

/-! Paper II, red:normal. Right periods give invariance on left cosets.
Two factors are interchangeable when they give the same value in *every*
left and right context. This allows perturbations in an ideal to be discarded
without putting coordinates or a distance on its quotient. -/
@[expose] public section
namespace QINilpotent.PaperII
open Filter Topology NNReal
variable {G X L : Type*} [Group G] {f : G → X}

def periods (f : G → X) : Subgroup G where
  carrier := {a | ∀ x, f (x * a) = f x}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb x
    rw [← mul_assoc, hb, ha]
  inv_mem' := by
    intro a ha x
    simpa using (ha (x*a⁻¹)).symm

def Same (f : G → X) (a b : G) : Prop := ∀ x y, f (x * a * y) = f (x * b * y)

variable {a b c d : G}

theorem Same.refl (f : G → X) (a : G) : Same f a a := fun _ _ => rfl

theorem Same.trans (h : Same f a b) (h' : Same f b c) : Same f a c :=
  fun x y => (h x y).trans (h' x y)

theorem Same.mul (h : Same f a b) (h' : Same f c d) : Same f (a*c) (b*d) := by
  intro x y
  simpa only [mul_assoc] using (h x (c*y)).trans (by simpa only [mul_assoc] using h' (x*b) y :
    f (x*b*(c*y)) = f (x*b*(d*y)))

theorem Same.pow (h : Same f a b) (n : ℕ) : Same f (a^n) (b^n) := by
  induction n with
  | zero => simp [Same]
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

variable [MetricSpace G] [IsTopologicalGroup G] [MetricSpace X]

theorem same_limit (hf : Continuous f) {u v : ℕ → G}
    (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b))
    (h : ∀ n, Same f (u n) (v n)) : Same f a b := by
  intro x y
  have lu := (hf.tendsto _).comp ((hu.const_mul x).mul_const y)
  have lv := (hf.tendsto _).comp ((hv.const_mul x).mul_const y)
  exact tendsto_nhds_unique (lu.congr' (Eventually.of_forall fun n => h n x y)) lv

variable [NormedAddCommGroup L] [NormedSpace ℝ L] (e : ExpChart G L)

/-- Addition of a vector invisible in all contexts preserves the observed
exponential. The two products in the limit differ by invisible factors. -/
theorem discard_vector (hf : Continuous f) (y z : L)
    (hz : ∀ r : ℝ, Same f (e.exp (r • z)) 1) :
    Same f (e.exp (y + z)) (e.exp y) := by
  apply same_limit hf (e.trotter y z) (by simpa only [add_zero] using e.trotter y 0 :
    Tendsto (fun n : ℕ => (e.exp ((n : ℝ)⁻¹ • y) * e.exp ((n : ℝ)⁻¹ • (0 : L))) ^ n)
      atTop (𝓝 (e.exp y)))
  intro n
  apply Same.pow
  apply Same.mul (Same.refl _ _)
  rw [smul_zero, e.zero]
  exact hz _

variable [IsIsometricSMul G G] {K : ℝ≥0}

/-- Conjugate small elements by possibly unbounded periods. The estimate
is uniform in the period because the metric is left invariant. -/
theorem period_limit (hf : LipschitzWith K f) (u v w : ℕ → G)
    (hu : ∀ n, u n ∈ periods f) (hv : Tendsto v atTop (𝓝 1))
    (hw : Tendsto w atTop (𝓝 a))
    (he : ∀ n, Same f (u n * v n * (u n)⁻¹) (w n)) :
    a ∈ periods f := by
  intro x
  have bound (n : ℕ) : dist (f (x * w n)) (f x) ≤ (K : ℝ) * dist (v n) 1 := by
    have eq := he n x 1
    have inv : ∀ g, f (g * (u n)⁻¹) = f g := (periods f).inv_mem (hu n)
    have per : ∀ g, f (g * u n) = f g := hu n
    rw [mul_one, mul_one, ← mul_assoc, ← mul_assoc, inv] at eq
    rw [← eq, ← per x]
    have b := hf.dist_le_mul ((x * u n) * v n) ((x * u n) * 1)
    rw [dist_mul_left, mul_one] at b
    exact b
  have lim : Tendsto (fun n => (K : ℝ) * dist (v n) 1) atTop (𝓝 0) := by
    simpa using (tendsto_iff_dist_tendsto_zero.mp hv).const_mul (K : ℝ)
  exact tendsto_nhds_unique ((hf.continuous.tendsto _).comp (hw.const_mul x))
    (tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) bound lim))

end QINilpotent.PaperII
