module

public import QINilpotent.PaperI.UpperLengths.Weights

/-! The physical hypotheses and the closed inequalities for a feasible height. All auxiliary readings use the whole alternating form. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace

variable {ι κ Λ : Type} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {τ : U →ₗ[ℝ] Dual ℝ U} [Fintype ι] [DecidableEq ι] {A : Diagonal T ι}
variable {P : Plan A τ κ Λ} {γ δ t b c : ℝ}
variable {r : Dual ℝ U → Axis ι κ Λ → ℝ}

structure Initial (P : Plan A τ κ Λ) (r : Dual ℝ U → Axis ι κ Λ → ℝ) (γ : ℝ) : Prop where
  raw : ∀ l j, r l j ∈ Icc (0:ℝ) 1
  space : ∀ i j, r (A.x i) (.space j) < 1 / 2
  time : ∀ i, r (A.x i) .clock < 1/3 ∧ r (A.p i) .clock ≤ 2/3
  silent : P.mixed = false → ∀ i, r (A.x i) .clock ≤ 1/4
  upper : ∀ i j, r (A.x i) (.upper j) ≤ 1/4 ∧ r (A.p i) (.upper j) ≤ 1/2
  lower : ∀ i j, r (A.x i) (.lower j) ≤ 1/4 ∧ r (A.p i) (.lower j) ≤ 1/2
  gain : ∀ z ∈ T.first, r (τ.flip z) .clock ≤ γ ∧ ∀ j, r (τ.flip z) (.upper j) ≤ γ
  cross : ∀ i j, r (τ.flip (P.big i)) (.lower j) ≤ γ

noncomputable def bottom (P : Plan A τ κ Λ) : ℝ := if P.mixed then 1 else 0

def Within (r : Dual ℝ U → Axis ι κ Λ → ℝ) (δ t : ℝ) (l : Dual ℝ U) (s : ℝ) :=
  ∀ j, scale δ t j * r l j ≤ s

structure Budget (P : Plan A τ κ Λ) (r : Dual ℝ U → Axis ι κ Λ → ℝ) (δ t : ℝ) : Prop where
  floor : bottom P ≤ t
  regular : ∀ i, Within r δ t (A.x i) t
  passive : ∀ i, Within r δ t (A.p i) t
  upper : ∀ i, Within r δ t (τ.flip (P.big i)) (2+t-topLen δ t)
  lower : ∀ i, Within r δ t (τ.flip (P.small i)) (2+t-botLen δ t)
  support : ∀ i, A.p i P.y ≠ 0 → 4 * r (A.x i) .clock ≤ t

theorem Plan.supported {i : ι} (h : A.p i P.y ≠ 0) : P.mixed = true := by
  by_contra! h'
  exact h (((A.common _).mp (P.heat (by simpa using h')).1).2 i)

theorem bottom_nonneg : 0 ≤ bottom P := by unfold bottom; split <;> norm_num

theorem Budget.nonneg (h : Budget P r δ t) : 0 ≤ t := bottom_nonneg.trans h.floor

omit [Fintype ι] [DecidableEq ι] in
theorem scale_mono (δ : ℝ) (h : b ≤ c) (j : Axis ι κ Λ) : scale δ b j ≤ scale δ c j := by
  cases j <;> simp only [scale,topLen,botLen] <;> linarith

end QINilpotent.PaperI.Upper
