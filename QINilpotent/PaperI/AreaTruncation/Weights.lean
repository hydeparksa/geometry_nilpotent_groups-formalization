module

public import QINilpotent.PaperI.AreaWindow.Product

/-! The two opposite dyadic weights for a doubled letter and their behaviour under delay. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

variable {x y : Hilbert μ} {p q : ℕ → Hilbert μ}

noncomputable def lower (p : ℕ → Hilbert μ) (n : ℕ) := (2^n:ℝ)⁻¹ • p n
noncomputable def raise (p : ℕ → Hilbert μ) (n : ℕ) := (2^n:ℝ) • p n
noncomputable def jump (p : ℕ → Hilbert μ) (n : ℕ) := p n - delay 0 p n

theorem lower_delay (hp : Squares (lower p)) :
    Squares (lower (delay 0 p)) := by
  have he : lower (delay 0 p) = fun n => (2:ℝ)⁻¹ • delay 0 (lower p) n := by
    funext n
    cases n with
    | zero => simp [lower,delay]
    | succ n => rw [lower,delay_succ,delay_succ,lower,pow_succ,mul_inv_rev,smul_smul]
  rw [he]
  have h₀ : PolyMoments μ (0 : Hilbert μ) := (Squares.zero (μ := μ)).poly 0
  exact (hp.delay h₀).smul _

theorem raise_delay (hp : Squares (raise p)) (hx : PolyMoments μ x) :
    Squares (raise (delay x p)) := by
  have he : raise (delay x p) = delay x (fun n => (2:ℝ) • raise p n) := by
    funext n
    cases n with
    | zero => simp [raise,delay]
    | succ n => rw [raise,delay_succ,delay_succ,raise,pow_succ',smul_smul]
  rw [he]
  exact (hp.smul 2).delay hx

theorem lower_jump (hp : Squares (lower p)) : Squares (lower (jump p)) := by
  unfold lower jump
  simpa only [lower,smul_sub] using hp.sub (lower_delay hp)

theorem raise_jump (hp : Squares (raise (fun n => x - p n))) (hx : PolyMoments μ x) :
    Squares (raise (jump p)) := by
  have he (n : ℕ) : delay x (fun m => x - p m) n = x - delay 0 p n := by
    cases n <;> simp [delay]
  unfold raise jump
  simpa only [raise,smul_sub,he,sub_sub_sub_cancel_left] using (raise_delay hp hx).sub hp

theorem product_weights (hx : All x) (hy : All y) (n : ℕ) :
    product ((2^n:ℝ)⁻¹ • x) ((2^n:ℝ) • y) = product x y := by
  rw [product_smul (hx.smul _) hy,product_comm _ y,product_smul hy hx,
    smul_inv_smul₀ (by positivity : (2^n:ℝ) ≠ 0),product_comm]

theorem product_lower (hx : All x) (hy : All y) (n : ℕ) :
    product ((2^n:ℝ)⁻¹ • x) ((2^n:ℝ)⁻¹ • y) = ((2^n:ℝ)^2)⁻¹ • product x y := by
  rw [product_smul (hx.smul _) hy,product_comm _ y,product_smul hy hx,
    smul_smul,← pow_two,inv_pow,product_comm]

end QINilpotent.PaperI.Areas
