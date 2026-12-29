module

public import QINilpotent.PaperI.UpperTrial.Actual

/-! A conclusion on the same list, expressed at physical power infima. The excluded endpoint is part of the conclusion. -/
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
variable {q d ε : ℝ}
variable (h : Initial P r γ) (m : Margin γ δ) (k : Range δ t) (w : Budget P r δ t)

structure Returned (P : Plan A τ κ Λ) (r : Dual ℝ U → Axis ι κ Λ → ℝ)
    (δ q d : ℝ) : Prop where
  endpoint : 2 + bottom P < d
  regular : ∀ i, Within r δ q (A.x i) (d-2)
  passive : ∀ i, Within r δ q (A.p i) (d-2)
  upper : ∀ i, Within r δ q (τ.flip (P.big i)) (d-topLen δ q)
  lower : ∀ i, Within r δ q (τ.flip (P.small i)) (d-botLen δ q)
  mixed : ∀ i, A.p i P.y ≠ 0 → 2 * r (A.x i) .clock ≤ d-3

def Improves (P : Plan A τ κ Λ) (r : Dual ℝ U → Axis ι κ Λ → ℝ) (δ : ℝ) :=
  ∀ (q : ℚ) (d : ℝ), Range δ q → Trial P r δ q d → Returned P r δ q d

omit [Fintype ι] [DecidableEq ι] in
theorem Within.reduce (raw : ∀ l j, r l j ∈ Icc (0:ℝ) 1) {l : Dual ℝ U}
    (bnd : Within r δ q l b) (le : t ≤ q) (e : b ≤ c) :
    Within r δ t l c := fun j =>
  ((mul_le_mul_of_nonneg_right (scale_mono δ le j) (raw l j).1).trans (bnd j)).trans e

include h in
theorem Returned.reduce (small : 0 < ε) (R : Returned P r δ q (2+t-ε)) (hq : t-ε/2 ≤ q)
    (sup : ∀ i, A.p i P.y ≠ 0 → 4 * r (A.x i) .clock < t-ε) :
    Budget P r δ (t-ε/2) := by
  refine ⟨by linarith [R.endpoint],fun i => Within.reduce h.raw (R.regular i) hq (by linarith),
    fun i => Within.reduce h.raw (R.passive i) hq (by linarith),
    fun i => Within.reduce h.raw (R.upper i) hq ?_,fun i => Within.reduce h.raw (R.lower i) hq ?_,
    fun i hi => by linarith [sup i hi]⟩
  · unfold topLen; linarith
  unfold botLen; linarith

end QINilpotent.PaperI.Upper
