module

public import QINilpotent.PaperII.Shared.Periods

/-! Paper II §2, red:normal. The two descending inductions implement the
calculation modulo higher trivial directions. The filtration is indexed
from zero, as in Mathlib's lower central series. -/
@[expose] public section
namespace QINilpotent
open Filter Topology NNReal

/-- Only the triangularity of conjugation is needed here. -/
structure Triangular {G L : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] (e : ExpChart G L) where
  depth : ℕ
  stage : ℕ → Submodule ℝ L
  start : stage 0 = ⊤
  stop : stage depth = ⊥
  ad : L → L →ₗ[ℝ] L
  conj : ∀ a y, e.exp a * e.exp y * (e.exp a)⁻¹ = e.exp (ad a y)
  raise : ∀ {p q : ℕ} {a y}, a ∈ stage p → y ∈ stage q →
    ad a y - y ∈ stage (p+1) ⊓ stage (q+1)

namespace PaperII
variable {G L X : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    (T : Triangular e) [MetricSpace X] {f : G → X}

def invisible (e : ExpChart G L) (f : G → X) (v : L) : Prop :=
  ∀ t : ℝ, Same f (e.exp (t • v)) 1

/-- In every context, conjugation n times agrees with keeping just the
linear term whenever the second difference is invisible. -/
theorem conjugate_power (hf : Continuous f) (a y : L)
    (h : invisible e f (T.ad a (T.ad a y - y) - (T.ad a y - y))) (n : ℕ) :
    Same f (e.exp a ^ n * e.exp y * (e.exp a ^ n)⁻¹)
      (e.exp (y + (n : ℝ) • (T.ad a y - y))) := by
  let d := T.ad a y - y
  induction n with
  | zero => simp [Same]
  | succ n ih =>
    have step := ((Same.refl f (e.exp a)).mul ih).mul (Same.refl f (e.exp a)⁻¹)
    simp only [← mul_assoc] at step
    have lhs : e.exp a ^ (n + 1) * e.exp y * (e.exp a ^ (n + 1))⁻¹ =
        e.exp a * e.exp a ^ n * e.exp y * (e.exp a ^ n)⁻¹ * (e.exp a)⁻¹ := by group
    rw [lhs]
    apply step.trans
    rw [T.conj, map_add (T.ad a), map_smul (T.ad a)]
    have alg : T.ad a y + (n : ℝ) • T.ad a d =
        y + ((n+1 : ℕ) : ℝ) • d + (n : ℝ) • (T.ad a d - d) := by
      rw [Nat.cast_succ, add_smul, one_smul, smul_sub]
      unfold d
      simp only [smul_sub]
      abel
    rw [alg]
    apply discard_vector e hf
    intro r
    rw [smul_smul]
    exact h _

variable [IsIsometricSMul G G] {K : ℝ≥0}

/-- The shift by the first difference is a period. Here y/n tends to zero
even though the conjugating powers need not remain in a compact set. -/
theorem difference_period (hf : LipschitzWith K f) (a y : L)
    (ha : e.exp a ∈ periods f)
    (hh : invisible e f (T.ad a (T.ad a y - y) - (T.ad a y - y))) :
    e.exp (T.ad a y - y) ∈ periods f := by
  let v (n : ℕ) := (n : ℝ)⁻¹ • y
  have hv : Tendsto v atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa [v] using h.smul_const y
  have hv' : Tendsto (fun n => e.exp (v n)) atTop (𝓝 1) := by
    simpa only [e.zero, Function.comp_def] using (e.exp.continuous.tendsto 0).comp hv
  let d := T.ad a y - y
  let w (n : ℕ) := v n + (n : ℝ) • (T.ad a (v n) - v n)
  have hw : Tendsto w atTop (𝓝 d) := by
    have lim : Tendsto (fun n => v n + d) atTop (𝓝 d) := by simpa using hv.add_const d
    apply lim.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have nz : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    unfold w v d
    rw [map_smul (T.ad a), ← smul_sub, smul_smul, mul_inv_cancel₀ nz, one_smul]
  apply period_limit hf (fun n => e.exp a ^ n) _ _ ((periods f).pow_mem ha) hv'
    ((e.exp.continuous.tendsto d).comp hw)
  intro n
  apply conjugate_power T hf.continuous a (v n) _ n
  intro t
  unfold v
  rw [map_smul (T.ad a), ← smul_sub, map_smul (T.ad a), ← smul_sub, smul_smul]
  exact hh _


/-- For a fixed period in stage p, descend on the stage of the vector
being conjugated. The outer induction is used to make the new periods
invisible in all contexts. -/
theorem difference_invisible (hf : LipschitzWith K f) (p : ℕ)
    (deeper : ∀ v ∈ T.stage (p+1), e.exp v ∈ periods f → Same f (e.exp v) 1)
    {a : L} (ha : a ∈ T.stage p) (hper : e.exp a ∈ periods f) (y : L) :
    invisible e f (T.ad a y - y) := by
  let P (q : ℕ) := ∀ b ∈ T.stage q, invisible e f (T.ad a b - b)
  have last : P T.depth := by
    intro b hb r
    rw [T.stop] at hb
    have h : b = 0 := hb
    simp [h, e.zero, Same]
  have step (q : ℕ) (ih : P (q+1)) : P q := by
    intro b hb r
    have h := T.raise ha ((T.stage q).smul_mem r hb)
    rw [smul_sub, ← map_smul (T.ad a)]
    exact deeper _ h.1 (difference_period T hf a _ hper (ih _ h.2))
  have base : P 0 := Nat.decreasingInduction (motive := fun i _ => P i)
    (fun q _ => step q) last (Nat.zero_le _)
  exact base y (by rw [T.start]; exact Submodule.mem_top)

include T

/-- A right period can be removed even when followed by an arbitrary factor. -/
theorem period_in_context (hf : LipschitzWith K f) (g : G) (hg : g ∈ periods f) :
    Same f g 1 := by
  let P (p : ℕ) := ∀ v ∈ T.stage p, e.exp v ∈ periods f → Same f (e.exp v) 1
  have last : P T.depth := by
    intro v hv _
    rw [T.stop] at hv
    have h : v = 0 := hv
    rw [h, e.zero]
    exact Same.refl _ _
  have step (p : ℕ) (ih : P (p+1)) : P p := by
    intro a ha hper x b
    obtain ⟨y,rfl⟩ := e.exp.surjective b
    have drop := discard_vector e hf.continuous y _
      (difference_invisible T hf p ih ha hper y)
    rw [add_sub_cancel, ← T.conj] at drop
    have eq := drop x (e.exp a)
    simp only [mul_assoc, inv_mul_cancel, mul_one] at eq
    simpa only [mul_one, mul_assoc] using eq.trans (by
      rw [← mul_assoc, show ∀ z, f (z * e.exp a) = f z from hper])
  obtain ⟨a,rfl⟩ := e.exp.surjective g
  have base : P 0 := Nat.decreasingInduction (motive := fun i _ => P i)
    (fun p _ => step p) last (Nat.zero_le _)
  exact base a (by rw [T.start]; exact Submodule.mem_top) hg

theorem periods_normal (hf : LipschitzWith K f) : (periods f).Normal := by
  constructor
  intro a ha b x
  have h := period_in_context T hf a ha (x*b) b⁻¹
  simpa only [mul_assoc, one_mul, mul_inv_cancel, mul_one] using h

/-- Scalar assertion of red:normal, also valid for metric-valued observables. -/
theorem constant_on_normal_cosets (hf : LipschitzWith K f) (S : Set G)
    (h : ∀ g ∈ S, ∀ x, f (x*g) = f x) (g : G) (hg : g ∈ Subgroup.normalClosure S)
    (x : G) : f (x*g) = f x := by
  have := periods_normal T hf
  have inc : S ⊆ (periods f : Set G) := h
  exact (show g ∈ periods f from Subgroup.normalClosure_le_normal inc hg) x

end PaperII
end QINilpotent
