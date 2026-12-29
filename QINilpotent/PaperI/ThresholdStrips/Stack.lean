module

public import QINilpotent.PaperI.ThresholdStrips.Weights

/-! The vertical suspension and its conditional height law. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure Filter Topology PaperII PaperII.Weak


namespace Threshold.Strips
open Cuts Mark Examples.Heis
open scoped ENNReal NNReal

structure Stack (R : ℕ → ℝ) where
  D : Roof circle
  W : Weights R
  base : Base → ℕ
  measurable : Measurable base
  freq : ∀ i, circle {u | base u = i} = ENNReal.ofReal (W.p i)
  read : ∀ u, D.r u = R (base u)
  ge : ∀ i, 1 ≤ R i

theorem stack {R : ℕ → ℝ} (ge : ∀ i, 1 ≤ R i) (hs : Summable (weight R)) :
    Nonempty (Stack R) := by
  obtain ⟨W⟩ := weights ge hs
  obtain ⟨k,hk,h⟩ := partition W.pos W.sum
  let D : Roof circle :=
    ⟨rotation,rotation_ergodic,R ∘ k,(measurable_of_countable _).comp hk,fun u => ge _⟩
  exact ⟨D,W,k,hk,h,fun _ => rfl,ge⟩

namespace Stack
variable {R : ℕ → ℝ} (P : Stack R)

noncomputable abbrev B := P.D.cell

noncomputable def law : Measure P.B := ENNReal.ofReal P.W.d • P.D.raw
noncomputable def kind (q : P.B) := P.base q.val.1
noncomputable def height (q : P.B) := q.val.2

theorem kind_measurable : Measurable P.kind :=
  P.measurable.comp measurable_subtypeVal.fst

theorem height_measurable : Measurable P.height := measurable_subtypeVal.snd

theorem here (q : P.B) : P.height q ∈ Ico 0 (R (P.kind q)) := by
  rw [kind,← P.read]
  exact q.property

theorem cond (i : ℕ) :
    MeasurePreserving (fun q => P.height q / R i) (P.law.restrict {q | P.kind q = i})
      (ENNReal.ofReal (P.W.C * weight R i) • volume.restrict (Ico (0:ℝ) 1)) := by
  have hp := zero_lt_one.trans_le (P.ge i)
  have he (u) (h : P.base u = i) : P.D.r u = R i := by rw [P.read,h]
  have hm : MeasurableSet {u | P.base u = i} := measurableSet_eq_fun
    P.measurable measurable_const
  have h := (P.D.raw_height hm hp he).smul_measure (ENNReal.ofReal P.W.d)
  rw [P.freq,smul_smul,smul_smul,← ENNReal.ofReal_mul P.W.hd.le,
    ← ENNReal.ofReal_mul (mul_pos P.W.hd (P.W.pos i)).le,P.W.law] at h
  rw [law,Measure.restrict_smul]
  exact h

theorem mass (i : ℕ) :
    P.law {q | P.kind q = i} = ENNReal.ofReal (P.W.C * weight R i) := by
  have h := (P.cond i).measure_preimage (s := univ) MeasurableSet.univ.nullMeasurableSet
  simpa only [preimage_univ,smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
    Real.volume_Ico,sub_zero,ENNReal.ofReal_one,mul_one] using h

instance probability : IsProbabilityMeasure P.law where
  measure_univ := by
    have hu : (univ : Set P.B) = ⋃ i, {q | P.kind q = i} :=
      Set.ext fun q => ⟨fun _ => mem_iUnion.mpr ⟨_,rfl⟩,fun _ => mem_univ _⟩
    rw [hu,measure_iUnion]
    · simp_rw [P.mass]
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun i => (mul_pos P.W.hC (weight_pos P.ge i)).le) P.W.total.summable,
        P.W.total.tsum_eq,ENNReal.ofReal_one]
    · exact fun i j ne => disjoint_left.mpr fun _ h h' => ne (Eq.trans (Eq.symm h) h')
    exact fun _ => measurableSet_eq_fun P.kind_measurable measurable_const

end Stack

end Threshold.Strips

end QINilpotent.PaperI
