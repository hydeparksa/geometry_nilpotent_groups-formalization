module

public import QINilpotent.PaperII.Serre.Variation

/-! Arbitrary scalar labels on the generators give commuting grading operators. Here we construct each derivation separately. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {i j k : ι} {x y z : L} {n m : ℕ} {a b : ℤ}

def scale (r : K) (x : L) : Jet (0 : LieDerivation K L L) := ⟨x,r • x,0⟩

theorem scale_lie (r s : K) (x y : L) : ⁅scale r x,scale s y⁆ = scale (r+s) ⁅x,y⁆ := by
  simp [scale,Jet.lie,add_smul,add_comm]

theorem scale_iter (r s : K) (x y : L) (n : ℕ) :
    iter (scale r x) n (scale s y) = scale (n*r+s) (iter x n y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iter_step,ih,scale_lie,iter_step]
    congr 1
    push_cast
    ring

variable (K) (A : Datum ι) (r : ι → K)

theorem scale_serre : Satisfies A (fun i => scale (r i) (gen K A i)) := by
  intro i j h
  rw [scale_iter,serre K A i j h]
  simp [scale,Jet.zero]

noncomputable def scaling : Variation K A 0 where
  hom := lift K (scale_serre K A r)
  first := fun i => by rw [lift_gen]; rfl

noncomputable def grading : LieDerivation K (Positive K A) (Positive K A) where
  toLinearMap := (scaling K A r).value
  leibniz' := by
    intro x y
    rw [Variation.rule,LieDerivation.zero_apply,LieDerivation.zero_apply,smul_zero,smul_zero,
      add_zero,sub_zero,← lie_skew ((scaling K A r).value x) y,sub_eq_add_neg]

theorem grading_gen (i : ι) : grading K A r (gen K A i) = r i • gen K A i := by
  change (lift K (scale_serre K A r) (gen K A i)).tangent = _
  rw [lift_gen]
  rfl

end QINilpotent.PaperII.Serre
