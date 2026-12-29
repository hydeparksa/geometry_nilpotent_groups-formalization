module

public import QINilpotent.PaperI.HeatRandom.Theorem

/-! The complex quadratic form implies equality with the formal adjoint on all compact tests. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Module Set
open MeasureTheory Measure PaperII PaperII.Weak Filter Topology Metric
open scoped SchwartzMap ContDiff
open FreeAlgebra (lift lift_ι_apply)
open Operator Heat

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] {ι : Type*} {X : ι → L} {P Q : Operator ι}
    [MeasurableSpace L] [BorelSpace L] {ν : Measure L} [IsAddHaarMeasure ν]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    (H : Stratified e δ i c)

omit [IsTopologicalGroup G] in
theorem Heat.mixed_separates {f g : 𝓢(L,ℝ)}
    (h : ∀ φ : Kernel e, mixed ν f φ = mixed ν g φ) : f = g := by
  have ae : ∀ᵐ x ∂ν, f x - g x = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((f.continuous.sub g.continuous).locallyIntegrable) ?_
    intro u s k
    let φ : Kernel e := ofChart u s k (by simp)
    have ht (x : L) : u x • (f x - g x) = f x * value φ x - g x * value φ x := by
      have r : value φ x = u x := value_ofChart _ _ _ _
      rw [r,smul_eq_mul,mul_comm,sub_mul]
    simp_rw [ht]
    rw [integral_sub (mixed_int ν f φ) (mixed_int ν g φ)]
    exact sub_eq_zero.mpr (h φ)
  apply SchwartzMap.ext
  exact congrFun (Measure.eq_of_ae_eq (ae.mono fun _ k => sub_eq_zero.mp k)
    f.continuous g.continuous)

omit [IsTopologicalGroup G] in
theorem Operator.pair_separates {φ ψ : Kernel e}
    (h : ∀ χ, regularPair ν φ χ = regularPair ν ψ χ) : φ = ψ := by
  have eq := mixed_separates (ν := ν) (f := asSchwartz φ) (g := asSchwartz ψ) (e := e) h
  apply Subtype.ext
  funext x
  obtain ⟨z,rfl⟩ := e.exp.surjective x
  exact DFunLike.congr_fun eq z

theorem Operator.Positive.self (hp : Positive ν H.central.smooth X P) :
    onK H.central.smooth X (adj P) = onK H.central.smooth X P := by
  apply LinearMap.ext
  intro φ
  apply pair_separates (ν := ν)
  intro ψ
  obtain ⟨t,_,e⟩ := hp φ ψ
  rw [complex_pair] at e
  have a := congrArg Complex.im e
  simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,zero_mul,one_mul,zero_add] at a
  have b := regular_skew ν H X
  rw [b.symm _ ψ,show regularPair ν ψ (onK H.central.smooth X (adj P) φ) =
    regularPair ν (onK H.central.smooth X P ψ) φ from (b.adjoint P ψ φ).symm]
  exact sub_eq_zero.mp a

end QINilpotent.PaperI.Estimates
