module

public import QINilpotent.PaperI.HullNet.Charts
public import QINilpotent.PaperI.NetLimits.Rebase

/-! Uniform word constants after a bounded change of the map and arbitrary changes of basepoint. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Metric
open scoped ContDiff

open Geometry

variable {G H : Type*} [Group G] [Group H] {B : Set G} {R : Set H} {K J : ℕ}

theorem compact_word [TopologicalSpace G] {L : Type*} [NormedAddCommGroup L]
    [NormedSpace ℝ L] (e : ExpChart G L) (hB : B ∈ 𝓝 (1:G)) {A : Set G} (hA : IsCompact A) :
    ∃ n : ℕ, A ⊆ B^n := by
  obtain ⟨r,hr,inB⟩ := Metric.mem_nhds_iff.mp
    (show e.exp ⁻¹' B ∈ 𝓝 (0:L) from e.exp.continuous.continuousAt.preimage_mem_nhds
      (by rwa [e.zero]))
  obtain ⟨k,hk⟩ := hA.exists_bound_of_continuousOn e.exp.symm.continuous.continuousOn
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (k/r))
  have pos : 0 < (n:ℝ) := (le_max_left _ _).trans_lt hn
  have large := (div_lt_iff₀ hr).mp ((le_max_right _ _).trans_lt hn)
  refine ⟨n,fun x hx => ?_⟩
  have h : (n:ℝ)⁻¹ • e.exp.symm x ∈ ball (0:L) r := by
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),
      inv_mul_lt_iff₀ pos]
    exact (hk _ hx).trans_lt large
  simpa only [e.nat_pow,smul_inv_smul₀ pos.ne',e.exp.apply_symm_apply] using
    (Set.pow_mem_pow (n := n) (show e.exp _ ∈ B from inB h))

theorem compose_words {a b c : H} {k n : ℕ} (u : a⁻¹*b ∈ R^k) (v : b⁻¹*c ∈ R^n) :
    a⁻¹*c ∈ R^(k+n) := by
  rw [pow_add]
  simpa only [mul_assoc,mul_inv_cancel_left] using Set.mul_mem_mul u v

def enlarged (K J : ℕ) := K * (J+J+1) + J + J

theorem adjust_qi (b₁ : 1 ∈ B) (r₁ : 1 ∈ R) {f b : G → H} (h : WordQI B R K f)
    (close : ∀ x, (f x)⁻¹*b x ∈ R^J ∧ (b x)⁻¹*f x ∈ R^J) (a : G) :
    WordQI B R (enlarged K J) (rebased b a) := by
  have hj : K ≤ K * (J+J+1) := Nat.le_mul_of_pos_right _ (by omega)
  constructor
  · simp [rebased]
  · intro x y n hxy
    rw [rebased_diff]
    have hb : (a*x)⁻¹*(a*y) ∈ B^n := by simpa [mul_assoc] using hxy
    have hu := compose_words (compose_words (close (a*x)).2 (h.upper _ _ n hb)) (close (a*y)).1
    have ht : J+K*(n+1)+J ≤ enlarged K J * (n+1) := by
      unfold enlarged
      rw [Nat.mul_succ K n,Nat.mul_succ _ n]
      have h' := Nat.mul_le_mul_right n hj
      rw [add_mul _ J n,add_mul _ J n]
      omega
    exact Set.pow_subset_pow_right r₁ ht hu
  · intro x y n hxy
    rw [rebased_diff] at hxy
    have hl := compose_words (compose_words (close (a*x)).1 hxy) (close (a*y)).2
    have ht : K * (J+n+J+1) ≤ enlarged K J * (n+1) := by
      rw [show J+n+J+1 = (J+J+1)+n by omega,mul_add,add_comm]
      unfold enlarged
      rw [Nat.mul_succ _ n]
      have h' := Nat.mul_le_mul_right n hj
      rw [add_mul _ J n,add_mul _ J n]
      omega
    simpa [mul_assoc] using Set.pow_subset_pow_right b₁ ht (h.lower _ _ _ hl)
  · intro y
    obtain ⟨x,hx⟩ := h.onto (b a * y)
    refine ⟨a⁻¹*x,Set.pow_subset_pow_right r₁ (show K+J ≤ enlarged K J by
      unfold enlarged; omega) ?_⟩
    simpa [rebased,mul_assoc] using compose_words hx (close x).1

end QINilpotent.PaperI.Hull
