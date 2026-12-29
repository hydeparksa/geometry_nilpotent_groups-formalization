module

public import QINilpotent.PaperI.UpperLengths.Setting

/-! Uniform bounds before minimisation. Off the clock the regular readings are strictly below a half. -/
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
variable (h : Initial P r γ) (m : Margin γ δ) (k : Range δ t)

theorem Margin.gain (m : Margin γ δ) : γ < 1-2*δ := by
  nlinarith [m.room,m.pos,m.nonneg]

include h m k

theorem Initial.upper_half (i : ι) (j : Axis ι κ Λ) (ne : j ≠ .clock) :
    scale δ t j * r (A.x i) j < 1/2 := by
  have H := m.limits k j
  cases j with
  | space l => simpa [scale] using h.space i l
  | clock => contradiction
  | upper j =>
    have e := (h.upper i j).1
    have d := (m.bounds k).2.2
    rw [scale] at H ⊢
    nlinarith [H.1]
  | lower j =>
    have e := (h.lower i j).1
    obtain ⟨p,q,z⟩ := m.bounds k
    rw [scale]
    nlinarith

theorem Initial.u (i : ι) (j : Axis ι κ Λ) :
    scale δ t j * r (A.x i) j < 2/3 := by
  by_cases hj : j = .clock
  · subst j; rw [scale]; linarith [(h.time i).1]
  linarith [h.upper_half m k i j hj]

theorem Initial.v (i : ι) (j : Axis ι κ Λ) :
    scale δ t j * r (A.p i) j ≤ 4/3 := by
  have H := m.limits k j
  cases j with
  | space l => rw [scale]; linarith [(h.raw (A.p i) (.space l)).2]
  | clock => rw [scale]; linarith [(h.time i).2]
  | upper j => nlinarith [H.1,H.2,(h.upper i j).2]
  | lower j => nlinarith [H.1,H.2,(h.lower i j).2]

theorem Initial.subquadratic (z : U) (hz : z ∈ T.first) (j : Axis ι κ Λ) :
    scale δ t j * r (τ.flip z) j < 2 := by
  have H := m.limits k j
  have e := (h.raw (τ.flip z) j).2
  have cmp := mul_le_of_le_one_right H.1.le e
  cases j with
  | space l => rw [scale]; linarith
  | clock => rw [scale]; linarith [(h.gain z hz).1,m.gain,m.pos]
  | upper j => exact cmp.trans_lt (m.bounds k).2.2
  | lower j => exact cmp.trans_lt ((m.bounds k).2.1.trans (m.bounds k).2.2)

end QINilpotent.PaperI.Upper
