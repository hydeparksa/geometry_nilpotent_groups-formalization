module

public import QINilpotent.PaperI.ListBand.Truncated

/-! Polynomial size of the constants in the scalar and vector estimates. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {x y z : Hilbert μ} {u v : ℤ → Hilbert μ} {s : Finset ℤ}
variable {ρ C M R : ℝ} {d : ℤ}
    {T U A : ℤ → Hilbert μ →L[ℝ] Hilbert μ}
variable {G : Type*} [Group G] {K : Set G}
    {S : ℤ → Action G (Hilbert μ)} {P : ∀ i, Spatial (S i)}

theorem exponent_cost : Allowance (fun p => p.toReal) :=
  ⟨fun _ => ENNReal.toReal_nonneg,1,1,zero_le_one,
    fun p _ _ => by simp⟩

theorem cost_mul {f g : ℝ≥0∞ → ℝ} (hf : Allowance f) (hg : Allowance g) :
    Allowance (fun p => f p * g p) :=
  ⟨fun p => mul_nonneg (hf.nonneg p) (hg.nonneg p),hf.cost.mul hg.cost hg.nonneg⟩

theorem maxCost_poly (hm : 0 ≤ M) (hc : 0 ≤ C) : Allowance (maxCost M C) := by
  have one := Allowance.const 1 zero_le_one
  exact (cost_mul exponent_cost (one.add (.const M hm))).add
    (cost_mul (cost_mul (one.add exponent_cost) (.const (2*C) (by positivity)))
      (.const (Real.exp 1) (by positivity)))

theorem transferCost_poly {D : ℝ} (hm : 0 ≤ M) (hc : 0 ≤ C) (hR : 0 ≤ R) (hd : ρ < 1)
    (hD : 0 ≤ D) : Allowance (transferCost M C R ρ D) := by
  have one := Allowance.const 1 zero_le_one
  exact (cost_mul exponent_cost ((maxCost_poly hm hc).scale
    (mul_nonneg hR (total_nonneg hd)))).add
    (cost_mul (cost_mul (one.add exponent_cost) (.const (2*D) (by positivity)))
      (.const (Real.exp 1) (by positivity)))

structure Positive [IsProbabilityMeasure μ] (A : ℤ → Hilbert μ →L[ℝ] Hilbert μ)
    (M C : ℝ) (d : ℤ) : Prop extends Averages A M C d where
  mass : ∀ i c, A i (Lp.const 2 μ c) = Lp.const 2 μ (M*c)
  moments : ∀ i (x : Hilbert μ), HasMoments μ (x : Ω → ℝ) → HasMoments μ (A i x : Ω → ℝ)

theorem moments_abs (h : HasMoments μ (x : Ω → ℝ)) :
    HasMoments μ ⇑(|x| : Hilbert μ) := h.abs.congr (Lp.coeFn_abs _).symm

theorem moments_sum (h : ∀ i ∈ s, HasMoments μ (u i : Ω → ℝ)) :
    HasMoments μ (∑ i ∈ s, u i : Hilbert μ) :=
  (HasMoments.sum s h).congr (Lp.coeFn_fun_finsetSum s u).symm

end QINilpotent.PaperI.Transfer
