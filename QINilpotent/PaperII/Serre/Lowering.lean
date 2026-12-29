module

public import QINilpotent.PaperII.Serre.Repeated

/-! Paper II §13, split:root. The lowering variation kills every defining relation, including relations with the varied generator in the final position. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {i j k : ι} {x y z : L} {n m : ℕ} {a b : ℤ}
    {A : Datum ι}
    {u v w : Positive K A} {D : LieDerivation K (Positive K A) (Positive K A)}
variable [DecidableEq ι] (K) (A : Datum ι) (i : ι)

noncomputable def axis : LieDerivation K (Positive K A) (Positive K A) :=
  grading K A (fun j => (A.entry i j : K))

theorem axis_gen (j : ι) :
    axis K A i (gen K A j) = (A.entry i j : K) • gen K A j := grading_gen _ _ _ _

theorem axis_self : axis K A i (gen K A i) = (2:K) • gen K A i := by
  simp [axis_gen,Datum.entry]

theorem axis_other {j : ι} (h : i ≠ j) :
    axis K A i (gen K A j) = -(A.bond i j : K) • gen K A j := by
  simp [axis_gen,Datum.entry,h]

noncomputable def lowerLetter (j : ι) : Jet (axis K A i) :=
  if i = j then Jet.marked _ (gen K A j) else Jet.pure _ (gen K A j)

theorem lower_serre : Satisfies A (lowerLetter K A i) := by
  intro j k ne
  by_cases a : i = j
  · subst j
    rw [lowerLetter,ite_eq_left rfl,lowerLetter,ite_eq_right ne,
      Jet.repeated (axis_self K A i) (axis_other K A i ne),serre K A i k ne,
      neg_add_cancel,mul_zero,neg_zero,zero_smul]
    rfl
  by_cases b : i = k
  · subst k
    rw [lowerLetter,ite_eq_right a,lowerLetter,ite_eq_left rfl]
    have w := serre K A j i ne
    cases t : A.bond j i with
    | zero =>
      rw [t] at w
      rw [Jet.final_once,axis_other K A i a,A.zero _ _ t,Nat.cast_zero,neg_zero,zero_smul]
      change ⁅gen K A j,gen K A i⁆ = 0 at w
      rw [w]
      rfl
    | succ n =>
      rw [t] at w
      rw [Jet.final_many (axis_other K A i a),w]
      rfl
  rw [lowerLetter,ite_eq_right a,lowerLetter,ite_eq_right b,Jet.untouched,serre K A j k ne]
  rfl

noncomputable def lowering : Variation K A (axis K A i) where
  hom := lift K (lower_serre K A i)
  first := by
    intro j
    rw [lift_gen,lowerLetter]
    split <;> rfl

theorem lower_gen (j : ι) : (lowering K A i).value (gen K A j) = 0 := by
  change (lift K (lower_serre K A i) (gen K A j)).tangent = _
  rw [lift_gen,lowerLetter]
  split <;> rfl

theorem coeff_gen (j : ι) :
    (lowering K A i).coeff (gen K A j) = if i = j then -1 else 0 := by
  change (lift K (lower_serre K A i) (gen K A j)).scalar = _
  rw [lift_gen,lowerLetter]
  split <;> rfl

omit [DecidableEq ι] in
theorem gen_ne : gen K A i ≠ 0 := by
  classical
  intro e
  have t := coeff_gen K A i i
  rw [e,map_zero,ite_eq_left rfl] at t
  exact one_ne_zero (neg_eq_zero.mp t.symm)

theorem lower_ad (u : Positive K A) (h : (lowering K A i).coeff u = 0) :
    (lowering K A i).value ⁅gen K A i,u⁆ =
      ⁅gen K A i,(lowering K A i).value u⁆ - axis K A i u := by
  rw [Variation.rule,lower_gen,coeff_gen,ite_eq_left rfl,h,zero_smul,sub_zero,
    neg_one_smul,zero_lie,add_zero,sub_eq_add_neg]

end QINilpotent.PaperII.Serre
