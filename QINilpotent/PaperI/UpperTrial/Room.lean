module

public import QINilpotent.PaperI.UpperTrial.Setting

/-! A single small loss controls all terms. A rational parameter slightly below the minimum can only decrease each input cost. -/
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

structure Room (P : Plan A τ κ Λ) (r : Dual ℝ U → Axis ι κ Λ → ℝ)
    (δ t q d ε : ℝ) : Prop where
  start : 0 ≤ q
  below : q ≤ t
  floor : 2 + bottom P ≤ d
  height : 2+t-ε ≤ d
  pos : 0 < ε
  small : 32 * ε < δ
  drift : t < 1 → t + 8 * ε < 1
  support : ∀ i, A.p i P.y ≠ 0 → 4 * r (A.x i) .clock < d - 2

namespace Room
variable (a : Room P r δ t q d ε)
include a

theorem admissible (k : Range δ t) : Range δ q := ⟨a.start,a.below.trans k.cap⟩

include h in
theorem below_bound {l : Dual ℝ U} {s : ℝ} (f : Within r δ t l s) :
    Below r δ q l (s+ε) := fun j =>
  ((mul_le_mul_of_nonneg_right (scale_mono δ a.below j)
    (h.raw l j).1).trans (f j)).trans_lt (lt_add_of_pos_right _ a.pos)

include m k in
theorem short (j : Axis ι κ Λ) (ne : j ≠ .clock) :
    scale δ q j ≤ 2-δ/2 := by
  have E := (a.admissible k).cap
  have F := m.pos
  have G := m.small
  cases j <;> first | contradiction | (simp only [scale,topLen,botLen]; linarith)

include m k h in
theorem hidden {z : U} (hz : z ∈ T.first) : Below r δ q (τ.flip z) (2-4*ε) := by
  intro j
  by_cases hj : j = .clock
  · subst j
    rw [scale]
    linarith [(h.gain z hz).1,m.gain,a.small,m.pos]
  have lt := a.short m k j hj
  have g := mul_le_of_le_one_right (m.limits (a.admissible k) j).1.le (h.raw (τ.flip z) j).2
  linarith [a.small,m.pos]

include h m k in
theorem supported (i : ι) (hi : A.p i P.y ≠ 0) : Below r δ q (A.x i) ((d-2)/2) := by
  intro j
  by_cases hj : j = .clock
  · subst j; rw [scale]; linarith [a.support i hi]
  have g := a.floor
  simp only [bottom,Plan.supported hi,ite_true] at g
  linarith [h.upper_half m (a.admissible k) i j hj]

end Room

end QINilpotent.PaperI.Upper
