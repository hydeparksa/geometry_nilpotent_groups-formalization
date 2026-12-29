module

public import QINilpotent.PaperII.WittBase.Four

/-! The two roots in dimension four are the sum and the difference of the two unit coordinates. -/
@[expose] public section
namespace QINilpotent.PaperII.Witt
open Module Set LieAlgebra
open Matrix Serre OrthogonalModel
open scoped RealInnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing
variable {I : Type*} [DecidableEq I] [Fintype I] {s : Signs ℂ I}
    {a b u v w z x y : I → ℂ} {X Y : Matrix I I ℂ} {P Q : Submodule ℂ (I → ℂ)}
    {B : LieSubalgebra ℂ (Matrix I I ℂ)}
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {e f : V}

def plusMinus (e f : V) (i : Bool) := if i then e+f else e-f

theorem double_weight (p : ‖e‖ = 1) (q : ‖f‖ = 1) (b : ⟪e,f⟫ = 0) (i j : Bool) :
    ⟪plusMinus e f i,plusMinus e f j⟫ = if i = j then 2 else 0 := by
  have a : ⟪f,e⟫ = 0 := by rw [real_inner_comm,b]
  cases i <;> cases j <;> norm_num [plusMinus,inner_add_left,inner_sub_left,inner_add_right,
    inner_sub_right,norm_sub_sq_real,norm_add_sq_real,p,q,a,b]

def doubleRoot (p : ‖e‖ = 1) (q : ‖f‖ = 1) (b : ⟪e,f⟫ = 0) : Roots doublePattern e where
  α := plusMinus e f
  unit := p
  independent := by
    apply Fintype.linearIndependent_iff.mpr
    intro w t i
    have g := congrArg (fun x => ⟪x,plusMinus e f i⟫) t
    change ⟪∑ j, w j • plusMinus e f j,plusMinus e f i⟫ = ⟪0,plusMinus e f i⟫ at g
    rw [sum_inner,inner_zero_left] at g
    cases i <;> simpa [real_inner_smul_left,double_weight p q b] using g
  span := by
    let N := Submodule.span ℝ (range (plusMinus e f))
    have h : e+f ∈ N := Submodule.subset_span ⟨true,rfl⟩
    have g : e-f ∈ N := Submodule.subset_span ⟨false,rfl⟩
    apply (N.smul_mem_iff (two_ne_zero (α := ℝ))).mp
    rw [show (2:ℝ) • e = (e+f) + (e-f) by module]
    exact N.add_mem h g
  cartan i j := by
    rw [← real_inner_self_eq_norm_sq,double_weight p q b,double_weight p q b]
    by_cases h : i = j <;> norm_num [h,Datum.entry,doublePattern]
  first i := by
    have a : ⟪f,e⟫ = 0 := by rw [real_inner_comm,b]
    cases i <;> simp [plusMinus,inner_add_left,inner_sub_left,p,a,
      doublePattern]
  label i := by
    rw [← real_inner_self_eq_norm_sq,double_weight p q b]
    have a : ⟪f,e⟫ = 0 := by rw [real_inner_comm,b]
    cases i <;> simp [plusMinus,inner_add_left,inner_sub_left,p,a,
      doublePattern]

end QINilpotent.PaperII.Witt
