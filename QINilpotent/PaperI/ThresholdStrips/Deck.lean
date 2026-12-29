module

public import QINilpotent.PaperI.ThresholdStrips.Law
public import Mathlib.Dynamics.Ergodic.Function

/-! The suspension uses unrestricted height coordinates. Each step of the deck transformation descends by at least one. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure Filter Topology PaperII PaperII.Weak


namespace Threshold.Strips
open Cuts Mark Examples.Heis
open scoped ENNReal NNReal

variable {A : Type} [MeasurableSpace A] {μ : Measure A}

structure Roof (μ : Measure A) where
  T : A ≃ᵐ A
  erg : Ergodic T μ
  r : A → ℝ
  measurable : Measurable r
  ge : ∀ a, 1 ≤ r a

namespace Roof
variable (D : Roof μ)

noncomputable def slide : A × ℝ ≃ᵐ A × ℝ where
  toFun p := (D.T p.1,p.2 - D.r p.1)
  invFun p := (D.T.symm p.1,p.2 + D.r (D.T.symm p.1))
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := (D.T.measurable.comp measurable_fst).prodMk
    (measurable_snd.sub (D.measurable.comp measurable_fst))
  measurable_invFun := (D.T.symm.measurable.comp measurable_fst).prodMk
    (measurable_snd.add (D.measurable.comp (D.T.symm.measurable.comp measurable_fst)))

noncomputable def deck : Equiv.Perm (A × ℝ) := D.slide.toEquiv

theorem step (p : A × ℝ) : D.deck p = (D.T p.1,p.2 - D.r p.1) := rfl
theorem back (p : A × ℝ) : D.deck⁻¹ p = (D.T.symm p.1,p.2 + D.r (D.T.symm p.1)) := rfl

variable [IsProbabilityMeasure μ] in
theorem mp : MeasurePreserving D.slide (μ.prod volume) (μ.prod volume) :=
  D.erg.toMeasurePreserving.skew_product (g := fun a (y : ℝ) => y - D.r a)
    (measurable_snd.sub (D.measurable.comp measurable_fst))
    (ae_of_all _ fun a => (measurePreserving_sub_right volume (D.r a)).map_eq)

variable [IsProbabilityMeasure μ] in
theorem mp_deck (n : ℤ) :
    MeasurePreserving (D.deck^n) (μ.prod volume) (μ.prod volume) := by
  induction n using Int.induction_on with
  | zero => rw [zpow_zero]; exact MeasurePreserving.id _
  | succ i ih =>
    rw [zpow_add,zpow_one]
    exact ih.comp D.mp
  | pred i ih =>
    rw [zpow_sub,zpow_one]
    exact ih.comp (D.mp.symm _)

theorem down (n : ℤ) (p : A × ℝ) :
    ((D.deck^(n+1)) p).2 = ((D.deck^n) p).2 - D.r ((D.deck^n) p).1 := by
  rw [add_comm,zpow_add,zpow_one,Equiv.Perm.mul_apply,D.step]

theorem leftward (p : A × ℝ) : Antitone fun n : ℤ => ((D.deck^n) p).2 + n := by
  refine antitone_int_of_succ_le fun i => ?_
  rw [D.down,Int.cast_add,Int.cast_one]
  linarith [D.ge ((D.deck^i) p).1]

theorem decreasing (p : A × ℝ) : StrictAnti fun n : ℤ => ((D.deck^n) p).2 := by
  refine strictAnti_int_of_succ_lt fun i => ?_
  rw [D.down]
  linarith [D.ge ((D.deck^i) p).1]

noncomputable def move (t : ℝ) (p : A × ℝ) := (p.1,p.2 + t)

variable [IsProbabilityMeasure μ] in
theorem mp_move (t : ℝ) :
    MeasurePreserving (move t) (μ.prod volume) (μ.prod volume) :=
  (MeasurePreserving.id μ).prod (measurePreserving_add_right volume t)

omit [MeasurableSpace A] in
theorem move_add (s t : ℝ) (p : A × ℝ) : move s (move t p) = move (t+s) p := by
  simp [move,add_assoc]

omit [MeasurableSpace A] in
theorem move_zero (p : A × ℝ) : move 0 p = p := by simp [move]

theorem move_deck (n : ℤ) (t : ℝ) (p : A × ℝ) :
    move t ((D.deck^n) p) = (D.deck^n) (move t p) := by
  induction n using Int.induction_on generalizing p with
  | zero => simp
  | succ i ih =>
    rw [zpow_add,zpow_one,Equiv.Perm.mul_apply,ih,Equiv.Perm.mul_apply]
    congr 1
    simp [move,D.step]
    ring
  | pred i ih =>
    rw [zpow_sub,zpow_one,Equiv.Perm.mul_apply,ih,Equiv.Perm.mul_apply]
    congr 1
    simp [move,D.back]
    ring

end Roof

end Threshold.Strips

end QINilpotent.PaperI
