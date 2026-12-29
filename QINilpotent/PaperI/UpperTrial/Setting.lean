module

public import QINilpotent.PaperI.UpperLengths.Rational

/-! The inequalities used by the comparison on one list. Its lengths use q, its normalising height is d. -/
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

def Below (r : Dual ℝ U → Axis ι κ Λ → ℝ) (δ q : ℝ) (l : Dual ℝ U) (s : ℝ) :=
  ∀ j, scale δ q j * r l j < s

structure Trial (P : Plan A τ κ Λ) (r : Dual ℝ U → Axis ι κ Λ → ℝ) (δ q d : ℝ) where
  u : ℝ
  v : ℝ
  high : ℝ
  low : ℝ
  hidden : ℝ
  len : ∀ j : Axis ι κ Λ, scale δ q j ∈ Ioc (0:ℝ) 2
  floor : 2 + bottom P ≤ d
  pos : 0 < u
  uv : u ≤ v
  vh : v ≤ high
  hl : high ≤ low
  lh : low ≤ hidden
  regular : ∀ i, Below r δ q (A.x i) u
  passive : ∀ i, Below r δ q (A.p i) v
  upper : ∀ i, Below r δ q (τ.flip (P.big i)) high
  lower : ∀ i, Below r δ q (τ.flip (P.small i)) low
  last : ∀ i, Below r δ q (τ.flip (A.s i)) hidden
  support : ∀ i, A.p i P.y ≠ 0 → Below r δ q (A.x i) ((d-2)/2)
  upper_self : ∀ i, topLen δ q * (1 + r (τ.flip (P.big i)) (.upper i)) < d
  lower_self : ∀ i, botLen δ q * (1 + r (τ.flip (P.small i)) (.lower i)) < d
  pair : high + low < d
  rest : hidden + v < d
  ordered : u + v < d - 1
  cubic : u + u + v < d
  shorter : ∀ j : Axis ι κ Λ, j ≠ .clock → scale δ q j + u < d
  time : 2 + u < d ∨ (P.mixed = false ∧ v < 1 ∧ v + (3+v)/2 < d)

namespace Trial
variable (R : Trial P r δ q d)
include R

theorem height : 2 ≤ d := by linarith [R.floor,bottom_nonneg (P := P)]

theorem above (a : P.mixed = true) : 3 ≤ d := by
  simpa only [bottom,a,ite_true,show (2:ℝ)+1 = 3 by norm_num] using R.floor

theorem ordinary (a : P.mixed = true) : 2 + R.u < d :=
  R.time.resolve_right fun h => by simp [a] at h

end Trial

end QINilpotent.PaperI.Upper
