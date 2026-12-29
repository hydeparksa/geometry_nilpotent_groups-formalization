module

public import QINilpotent.PaperI.EstimateRockland.Regular

/-! Real and imaginary parts of the complex quadratic form on compact
tests. Real positivity and the formal adjoint identity suffice. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff

namespace Operator
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsAddHaarMeasure ν]
    {ι : Type*}

/-- A complex test expressed by its real and imaginary parts. -/
noncomputable def complexTest (φ ψ : Kernel e) (x : L) : ℂ :=
  value φ x + Complex.I * value ψ x

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L] in
theorem complex_pair_product (f g φ ψ : Kernel e) (x : L) :
    complexTest f g x * starRingEnd ℂ (complexTest φ ψ x) =
      ((value f x * value φ x + value g x * value ψ x : ℝ) : ℂ) +
        Complex.I * ((value g x * value φ x - value f x * value ψ x : ℝ) : ℂ) := by
  simp only [complexTest,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_add,
    Complex.ofReal_mul,Complex.ofReal_sub,mul_add,add_mul,neg_mul,mul_neg,
    mul_mul_mul_comm Complex.I _ Complex.I _,Complex.I_mul_I]
  ring

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem complex_pair (f g φ ψ : Kernel e) :
    (∫ x, complexTest f g x * starRingEnd ℂ (complexTest φ ψ x) ∂ν) =
      ((regularPair ν f φ + regularPair ν g ψ : ℝ) : ℂ) +
        Complex.I * ((regularPair ν g φ - regularPair ν f ψ : ℝ) : ℂ) := by
  simp_rw [complex_pair_product]
  have h := (pair_int ν f φ).add (pair_int ν g ψ)
  have k := (pair_int ν g φ).sub (pair_int ν f ψ)
  rw [integral_add _ _,integral_const_mul,
    integral_complex_ofReal,integral_complex_ofReal,integral_add (pair_int ν _ _) (pair_int ν _ _),
    integral_sub (pair_int ν _ _) (pair_int ν _ _)]
  · rfl
  · exact Complex.ofRealCLM.integrable_comp h
  · exact (Complex.ofRealCLM.integrable_comp k).const_mul Complex.I

/-- Fischer and Ruzhansky, §2.3, the quadratic form inequality. -/
def Positive (law : smoothLaw e) (X : ι → L) (P : Operator ι) : Prop :=
  ∀ φ ψ : Kernel e, ∃ t : ℝ, 0 ≤ t ∧
    (∫ x, complexTest (onK law X P φ) (onK law X P ψ) x *
      starRingEnd ℂ (complexTest φ ψ x) ∂ν) = t

theorem positive_of_real (H : Stratified e δ i c) (X : ι → L)
    {P : Operator ι} (hs : adj P = P)
    (hp : ∀ φ : Kernel e, 0 ≤ regularPair ν (onK H.central.smooth X P φ) φ) :
    Positive ν H.central.smooth X P := by
  intro φ ψ
  refine ⟨_,add_nonneg (hp φ) (hp ψ),?_⟩
  have B := regular_skew ν H X
  have eq := B.adjoint P ψ φ
  rw [hs,B.symm ψ] at eq
  rw [complex_pair,show regularPair ν (onK H.central.smooth X P ψ) φ =
      regularPair ν (onK H.central.smooth X P φ) ψ from eq,
    sub_self,Complex.ofReal_zero,mul_zero,add_zero]

end Operator

end QINilpotent.PaperI.Estimates
