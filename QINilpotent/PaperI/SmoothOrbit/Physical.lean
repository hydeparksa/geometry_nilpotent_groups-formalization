module

public import QINilpotent.PaperI.SmoothOrbit.Weights

/-! The derivative of the negative average is the original form plus an inverse-radius remainder. -/
@[expose] public section
namespace QINilpotent.PaperI.Window
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {S : Action G (Hilbert μ)} {R : FourthAction S}
    {a : L} {u v : Fourth μ}
variable {α : L →ₗ[ℝ] Fourth μ}
variable [FiniteDimensional ℝ L] {c : ℕ} (C : CentralFiltration e c)
    (hS : S.Strong) (h : Scalar.Closed S e (lower α))
variable {n : ℕ} {F : Frame e n} (K : F.Kernel)

namespace Frame.Kernel

noncomputable def smoothValue (R : FourthAction S) (α : L →ₗ[ℝ] Fourth μ) (r : ℝ) :=
  -weigh K.φ (samples R α F r)

noncomputable def candidate (R : FourthAction S) (α : L →ₗ[ℝ] Fourth μ) (r : ℝ) (x : L) :=
  α x + r⁻¹ • weigh (K.div x) (samples R α F r)

theorem scale (R : FourthAction S) (α : L →ₗ[ℝ] Fourth μ) (r : ℝ)
    (y : Hilbert μ) (x : L) :
    (∫ z, K.φ z * velocity S e α y (samples R α F r z) (r • x)) =
      r * (⟪embed (α x),y⟫ + ⟪embed (K.smoothValue R α r),S.D e x y⟫) := by
  let f (z : Params n) := ⟪embed (samples R α F r z),S.D e x y⟫
  have int : Integrable (fun z => K.φ z * f z) volume :=
    (K.smooth.continuous.mul (tested_cont _ _)).integrable_of_hasCompactSupport
      K.compact.mul_right
  have form (z : Params n) : K.φ z * velocity S e α y (samples R α F r z) (r • x) =
      r * (K.φ z * ⟪embed (α x),y⟫ - K.φ z * f z) := by
    rw [map_smul,smul_eq_mul,evaluate]
    unfold f
    ring
  simp_rw [form]
  rw [integral_const_mul,integral_sub
    ((K.smooth.continuous.integrable_of_hasCompactSupport K.compact).mul_const _) int,
    integral_mul_const,K.mass,one_mul,smoothValue,map_neg,inner_neg_left,
    weigh_test K.smooth.continuous K.compact (samples_cont _),sub_eq_add_neg]

include C hS h in
theorem pairing (R : FourthAction S) {r : ℝ} (hr : r ≠ 0) (x : L) :
    Pairing S e x (K.smoothValue R α r) (K.candidate R α r x) := by
  intro y hy
  have hh := tested_integral C hS h K R r hy x
  rw [K.scale,← weigh_test (K.div_cont C x) (K.compact_div x) (samples_cont _)] at hh
  rw [candidate,map_add,map_smul,inner_add_left,real_inner_smul_left]
  field_simp
  linarith

end Frame.Kernel

end QINilpotent.PaperI.Window
