module

public import QINilpotent.PaperI.AuditUniform.Schedule

/-! A single series of finite sets of tests dominates the entire unit ball with the indicated cancellations. Neither a basis of moments nor a Fourier cutoff is needed. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Uniform
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

open Metric
open scoped ContDiff

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {b m : ℕ} {A B : ℝ} {K : Set L} {φ : Kernel e}
variable [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    {ν : Measure L} [Measure.IsAddHaarMeasure ν] {h : ℕ}

structure Expansion (e : ExpChart G L) (ν : Measure L) (K : Set L) (m b : ℕ) where
  constant : ℝ
  positive : 0 < constant
  big : ℕ → ℝ
  small : ℕ → ℝ
  pos : ∀ n, 0 < small n
  first : 1 ≤ big 0 ∧ 1 ≤ small 0
  rank : ℕ → ℕ
  tests : ∀ n, Fin (rank n) → Kernel e
  amount : ∀ n, (1 + 2 * rank n) * small n ≤ (1/2:ℝ)^n * constant
  pool : ∀ n i, Pool ν K m b (extra (finrank ℝ L)) (big n) (small n) (tests n i)
  approx : ∀ n (φ : Kernel e), Pool ν K m b (extra (finrank ℝ L)) (big n) (small n) φ →
    ∃ z : Fin (rank n) → ℝ, (∀ i, |z i| ≤ 2) ∧
      Pool ν K m b (extra (finrank ℝ L)) (big (n+1)) (small (n+1))
        (φ - ∑ i, z i • tests n i)

omit [Measure.IsAddHaarMeasure ν] [BorelSpace L] [FiniteDimensional ℝ L] in
theorem Pool.mono (q : Pool ν K m b h A B φ) {A' B' : ℝ} (a : A ≤ A') (c : B ≤ B') :
    Pool ν K m b h A' B' φ :=
  ⟨q.support,q.moments,q.high.mono le_rfl a,q.low.mono le_rfl c⟩

theorem expansion (e : ExpChart G L) (ν : Measure L) [Measure.IsAddHaarMeasure ν]
    (k : IsCompact K) (m b : ℕ) :
    Nonempty (Expansion e ν K m b) := by
  let d := finrank ℝ L
  let h := extra d
  let T := (finrank ℝ (Jet L (b+h)) : ℝ)
  obtain ⟨R,q⟩ := k.exists_bound_of_continuousOn continuous_id.continuousOn
  let r := max R 1
  have hr : 0 < r := zero_lt_one.trans_le (le_max_right _ _)
  let a := max 2 (1 + 2 * ((1+r)^d * T))
  have ha : 2 ≤ a := le_max_left _ _
  let D := max ((2:ℝ)^h) (budget a d 0 ^ 2)
  have dp : 0 < D := (pow_pos zero_lt_two h).trans_le (le_max_left _ _)
  let H := budget a d
  let J (n : ℕ) := D / (H n)^2
  have hp (n) : 0 < H n := budget_pos ha _ _
  have jp (n) : 0 < J n := div_pos dp (pow_pos (hp _) _)
  have t (n : ℕ) := approximation e (ν := ν) (inv_pos.mpr (radius_pos ha n)) hr
    (fun x hx => (q x hx).trans (le_max_left _ _)) (hp n).le (J n) m b h
  choose r' b' f all approx using t
  have bound (n) : 1 + 2 * r' n ≤ H n :=
    rank_bound ha d n _ hr (show 0 ≤ T from Nat.cast_nonneg _) (le_max_right _ _) (b' n)
  refine ⟨D,dp,H,J,jp,⟨?_,?_⟩,r',f,fun n => total_bound ha d n dp.le _ (bound n),all,?_⟩
  · exact one_le_two.trans (ha.trans ((radius_min ha _).trans (budget_min ha _ _)))
  · exact (one_le_div (pow_pos (hp 0) 2)).mpr (le_max_right _ _)
  intro n φ z
  obtain ⟨c,hc,p⟩ := approx n φ z
  have x : (1+2*r' n)*H n ≤ H (n+1) := by
    unfold H
    rw [budget_sq,pow_two]
    exact mul_le_mul_of_nonneg_right (bound n) (hp n).le
  refine ⟨c,hc,p.mono x ?_⟩
  exact (mul_le_mul_of_nonneg_right x (pow_nonneg
    (add_nonneg (inv_nonneg.mpr (radius_pos ha n).le)
      (inv_nonneg.mpr (radius_pos ha n).le)) h)).trans
        (error_bound ha d n (le_max_left _ _))

end QINilpotent.PaperI.Estimates.Uniform
