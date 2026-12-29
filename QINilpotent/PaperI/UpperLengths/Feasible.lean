module

public import QINilpotent.PaperI.UpperLengths.Bounds

/-! At the chosen upper endpoint the clock gains and the shorter auxiliary length make all the inequalities feasible. -/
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

include h m in
theorem Initial.feasible : Budget P r δ (2-3*δ) := by
  let t := 2-3*δ
  have sm := m.small
  have hp := m.pos
  have k : Range δ t := ⟨by unfold t; linarith,le_rfl⟩
  have lt : 4/3 ≤ t := by unfold t; linarith
  have aux {z : U} (hz : z ∈ T.first) (j : Axis ι κ Λ)
      (cross : ∀ l, j = .lower l → r (τ.flip z) j ≤ γ) :
      scale δ t j * r (τ.flip z) j ≤ 2+t-topLen δ t := by
    have le : 1 ≤ 2+t-topLen δ t := by unfold topLen t; linarith
    have gain : 2*γ ≤ 2+t-topLen δ t := by unfold topLen t; linarith [m.gain]
    by_cases hs : ∃ l, j = .space l
    · obtain ⟨l,rfl⟩ := hs
      rw [scale,one_mul]
      exact (h.raw _ _).2.trans le
    have e : r (τ.flip z) j ≤ γ := by
      cases j with
      | space i => exact (hs ⟨i,rfl⟩).elim
      | clock => exact (h.gain z hz).1
      | upper i => exact (h.gain z hz).2 i
      | lower i => exact cross i rfl
    exact (mul_le_mul (m.limits k j).2 e (h.raw _ _).1 (by norm_num)).trans gain
  change Budget P r δ t
  refine ⟨?_,fun i j => by linarith [h.u m k i j],fun i j => (h.v m k i j).trans lt,
    fun i j => aux (T.common_le_first (P.upper_mem i).1) j ?_,fun i j => ?_,fun i _ => ?_⟩
  · unfold bottom; split <;> linarith
  · rintro l rfl
    exact h.cross i l
  · by_cases lo : ∃ l, j = .lower l
    · obtain ⟨l,rfl⟩ := lo
      have u := mul_le_of_le_one_right (m.limits k (.lower l : Axis ι κ Λ)).1.le
        (h.raw (τ.flip (P.small i)) (.lower l)).2
      rw [scale] at u ⊢
      unfold botLen at *
      linarith
    have a := aux (T.common_le_first (P.lower_mem i)) j (fun l e => (lo ⟨l,e⟩).elim)
    linarith [(m.bounds k).2.1]
  linarith [(h.time i).1]

end QINilpotent.PaperI.Upper
