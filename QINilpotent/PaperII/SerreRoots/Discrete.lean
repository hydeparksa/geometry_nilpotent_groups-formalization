module

public import QINilpotent.PaperII.SerreRoots.Criterion

/-! At fixed ordinary degree the Euclidean weight bound puts the integral counts in a finite box. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra
open scoped RealInnerProductSpace

variable {K ι V : Type*} [Field K] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [DecidableEq ι] [Fintype ι] {o i j : ι} {d e : ι → ℤ} {A : Datum ι}
namespace Realisation
variable (R : Realisation V A o)

noncomputable def simplePair (i : ι) : ℝ × V := ((unit i o : ℝ),R.beta i)

def Independent : Prop := LinearIndependent ℝ R.simplePair

noncomputable def combine := Fintype.linearCombination ℝ R.simplePair

theorem combine_apply (d : ι → ℤ) :
    R.combine (fun i => (d i : ℝ)) = ((d o : ℝ),R.weight d) := by
  rw [combine,Fintype.linearCombination_apply]
  apply Prod.ext
  · rw [Prod.fst_sum]
    exact degree_sum d
  rw [Prod.snd_sum]
  rfl

theorem kernel (h : R.Independent) : R.combine.ker = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro x hx
  exact funext (Fintype.linearIndependent_iff.mp h x hx)

theorem unique (h : R.Independent) (n : d o = e o) (w : R.weight d = R.weight e) : d = e := by
  have t := LinearMap.ker_eq_bot.mp (R.kernel h)
  have f : (fun i => (d i : ℝ)) = fun i => (e i : ℝ) :=
    t (by rw [R.combine_apply,R.combine_apply,n,w])
  exact funext (fun i => Int.cast_injective (α := ℝ) (congrFun f i))

theorem finite_support (K : Type*) [Field K] [CharZero K] (h : R.Independent) (n : ℤ) :
    {d | d o = n ∧ slice K A d ≠ ⊥}.Finite := by
  obtain ⟨C,_,l⟩ := R.combine.exists_antilipschitzWith (R.kernel h)
  let B := (C : ℝ) * max ‖(n : ℝ)‖ (Real.sqrt R.longest)
  refine (Set.Finite.pi (t := fun _ : ι => Icc 0 ⌊B⌋) (fun _ => finite_Icc _ _)).subset ?_
  rintro d ⟨p,m⟩ i _
  refine ⟨piece_nonneg m i,Int.le_floor.mpr ?_⟩
  have s : ‖R.weight d‖ ^ 2 ≤ R.longest :=
    (le_add_of_nonneg_right (mul_nonneg R.nonneg (sq_nonneg _))).trans (R.bound m)
  let x : ι → ℝ := fun j => d j
  calc
    (d i : ℝ) ≤ ‖x i‖ := le_abs_self _
    _ ≤ ‖x‖ := norm_le_pi_norm x i
    _ ≤ (C : ℝ) * ‖R.combine x‖ := ZeroHomClass.bound_of_antilipschitz R.combine l x
    _ ≤ B := by
      unfold x B
      rw [R.combine_apply,p,Prod.norm_def]
      exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (Real.le_sqrt_of_sq_le s)) C.coe_nonneg

end Realisation

end QINilpotent.PaperII.Serre
