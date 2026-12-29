module

public import QINilpotent.PaperI.AuditUniform.Pairing

/-! Controlling the finite kernels and the residuals in one expansion. The residuals converge by the assumed weak estimate itself. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Uniform
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

open Scaling

variable {G L Ω : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [MeasurableSpace Ω] {μ : Measure Ω}
    {u : Kernel e → ℕ → Ω → ℝ}
variable [MeasurableSpace L] {ν : Measure L} {m b : ℕ} {K : Set L}
    {φ : Kernel e} {q : Bool} {D : ℝ≥0∞ → ℝ}

namespace Expansion
variable (E : Expansion e ν K m b)

noncomputable def piece (u : Kernel e → ℕ → Ω → ℝ) (i n : ℕ) (o : Ω) : ℝ :=
  ∑ j : Fin (E.rank i), 2 * |u (E.tests i j) n o|

omit [MeasurableSpace Ω] in
theorem nonneg (i n : ℕ) (o : Ω) : 0 ≤ E.piece u i n o :=
  Finset.sum_nonneg fun _ _ => mul_nonneg zero_le_two (abs_nonneg _)

theorem residual (p : Pairing μ u) (s : Supported K φ) (c : Cancels ν m φ)
    (t : SmallTest (b + extra (finrank ℝ L)) 1 φ) (i : ℕ) :
    ∃ ψ : Kernel e, Pool ν K m b (extra (finrank ℝ L)) (E.big i) (E.small i) ψ ∧
      ∀ n, ∀ᵐ o ∂μ, |u φ n o| ≤ (∑ j ∈ Finset.range i, E.piece u j n o) + |u ψ n o| := by
  induction i with
  | zero =>
    refine ⟨φ,⟨s,c,t.mono le_rfl E.first.1,t.mono (Nat.le_add_right _ _) E.first.2⟩,?_⟩
    simp
  | succ i ih =>
    obtain ⟨ψ,h,j⟩ := ih
    obtain ⟨z,hz,r⟩ := E.approx i ψ h
    refine ⟨_,r,fun n => ?_⟩
    filter_upwards [j n,p.residual ψ _ (E.tests i) z n] with o ho eq
    rw [eq,Finset.sum_range_succ,add_assoc]
    refine ho.trans (add_le_add_right ?_ _)
    have b : |∑ k, z k * u (E.tests i k) n o| ≤ E.piece u i n o := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hz k) (abs_nonneg _)
    apply le_trans _ (add_le_add_left b _)
    simpa only [add_sub_cancel_left,add_sub_cancel] using abs_add_le (∑ k, z k * u (E.tests i k) n o)
      (u ψ n o - ∑ k, z k * u (E.tests i k) n o)

variable [IsProbabilityMeasure μ]

theorem finite (a : OnPool μ q ν K m b u D) (p : Pairing μ u) (d : Allowance D)
    (i : ℕ) : Control μ q (fun t => (1/2:ℝ)^i * (E.constant * D t)) (E.piece u i) := by
  have r (j : Fin (E.rank i)) := ((a.bound p (E.pool i j).support
    (E.pool i j).moments (E.pos i) (E.pool i j).low).abs).scale zero_le_two
  refine (Control.sum Finset.univ r).weaken (fun t => ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have z : 2 * E.rank i * E.small i ≤ (1/2:ℝ)^i * E.constant := by
    linarith [E.amount i,E.pos i]
  linarith [mul_le_mul_of_nonneg_right z (d.nonneg t)]

theorem bound (a : OnPool μ q ν K m b u D) (p : Pairing μ u) (d : Allowance D)
    (s : Supported K φ) (c : Cancels ν m φ) (t : SmallTest (b + extra (finrank ℝ L)) 1 φ) :
    ∀ n, ∀ᵐ o ∂μ, |u φ n o| ≤ ∑' i, E.piece u i n o := by
  choose ψ hp le using E.residual p s c t
  have r (i : ℕ) : Control μ q (fun t => (1/2:ℝ)^i * (E.constant * D t))
      (fun n o => |u (ψ i) n o|) := by
    refine (a.bound p (hp i).support (hp i).moments (E.pos i) (hp i).low).abs.weaken
      (fun t => ?_)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (d.nonneg t)
    apply le_trans _ (E.amount i)
    nlinarith [E.pos i,Nat.cast_nonneg (α := ℝ) (E.rank i)]
  have da := d.scale E.positive.le
  have e := (Control.geometric da r (fun _ _ _ => abs_nonneg _)).2
  have f := (Control.geometric da (E.finite a p d) E.nonneg).2
  intro n
  filter_upwards [e,f,ae_all_iff.mpr (fun i => le i n)] with o z y w
  have h := (y n).hasSum.tendsto_sum_nat.add (z n).tendsto_atTop_zero
  rw [add_zero] at h
  exact ge_of_tendsto h (Eventually.of_forall w)

end Expansion

end QINilpotent.PaperI.Estimates.Uniform
