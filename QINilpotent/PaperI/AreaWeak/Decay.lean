module

public import QINilpotent.PaperI.AreaWeak.ByParts
public import QINilpotent.PaperI.EstimateTests.Square
public import QINilpotent.PaperI.ListSquare.Weights

/-! Uniform moment estimates yield square estimates after any positive loss of height. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure

variable {d u : ℝ} {M : ℕ → Hilbert μ} {J : ℝ≥0∞ → ℝ}

theorem dyadic_ratio (u d : ℝ) (n : ℕ) :
    ((2:ℝ)^(u-d))^n * ((2^n:ℝ)^u)⁻¹ = ((2^n:ℝ)^d)⁻¹ := by
  rw [← Real.rpow_mul_natCast (by norm_num),mul_comm (u-d),
    Real.rpow_natCast_mul (by norm_num),Real.rpow_sub (by positivity)]
  have hu : 0 < (2^n:ℝ)^u := by positivity
  have hd : 0 < (2^n:ℝ)^d := by positivity
  field_simp

theorem dyadic_bounded (hj : Allowance J)
    (h : ∀ n : ℕ, Bound (fun p => J p*(2^n:ℝ)^u) (M n)) :
    BoundedSeq μ (fun n ω => ((2^n:ℝ)^u)⁻¹*M n ω) := by
  refine ⟨fun n _ ht => ((h n).all _ ht).const_smul ((2^n:ℝ)^u)⁻¹,J,hj,fun n p hp ht => ?_⟩
  have hp' : 0 < (2^n:ℝ)^u := by positivity
  change lpNorm (fun ω => ((2^n:ℝ)^u)⁻¹ • M n ω) p μ ≤ J p
  rw [lp_scalar,abs_of_pos (inv_pos.mpr hp'),inv_mul_le_iff₀ hp',mul_comm]
  exact (h n).le p hp ht

theorem dyadic_square [IsProbabilityMeasure μ] (hj : Allowance J)
    (h : ∀ n : ℕ, Bound (fun p => J p*(2^n:ℝ)^u) (M n)) (hd : u < d) :
    Square μ (fun n ω => ((2^n:ℝ)^d)⁻¹*M n ω) := by
  have hp : (2:ℝ)^(u-d) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hd)
  have he := Square.of_decay (summable_geometric_of_lt_one (by positivity) hp)
    (fun _ => by positivity) (dyadic_bounded hj h)
  simpa only [← mul_assoc,dyadic_ratio] using he

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}

noncomputable def atHeight (d : ℝ) (w : Family e μ) : Family e μ :=
  fun n => ((2^n:ℝ)^d)⁻¹ • w n

theorem atHeight_apply (d : ℝ) (w : Family e μ) (n : ℕ) (φ : Kernel e) :
    atHeight d w n φ = ((2^n:ℝ)^d)⁻¹ • w n φ := rfl

theorem atHeight_le {w : Family e μ} {φ : Kernel e} {n : ℕ} {x : Hilbert μ}
    (h : |w n φ| ≤ x) (d : ℝ) :
    ∀ᵐ ω ∂μ, |atHeight d w n φ ω| ≤ ((2^n:ℝ)^d)⁻¹*x ω := by
  rw [atHeight_apply]
  filter_upwards [abs_le_ae h,Lp.coeFn_smul ((2^n:ℝ)^d)⁻¹ (w n φ)] with ω hb he
  rw [he,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (by positivity : 0 < ((2^n:ℝ)^d)⁻¹)]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

end QINilpotent.PaperI.Areas
