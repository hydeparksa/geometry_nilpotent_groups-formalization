module

public import QINilpotent.PaperII.SerreIdeal.Commutators

/-! The restricted generators on the ideal satisfy the finite system of simple commutators. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra
open scoped RealInnerProductSpace

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {i j k : ι} {x y z : L} {n m : ℕ} {a b : ℤ}
    {A : Datum ι}
    {u v w : Positive K A} {D : LieDerivation K (Positive K A) (Positive K A)}
    [DecidableEq ι] {d e f : ι → ℤ}
variable {o : ι} {p q : (ι → ℤ) → Prop}
variable [Fintype ι]
attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable def system (K : Type*) [Field K] (A : Datum ι) (o : ι) :
    Chevalley K (A.base o) (End K (upper K A o)) where
  X := up K A
  Y := down K A
  H := diagonal K A
  hh i j := by
    have e : Commute (axis K A i.val).toLinearMap (axis K A j.val).toLinearMap :=
      grading_commute K A _ _
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact sub_eq_zero.mpr (DFunLike.congr_fun e x.val)
  hx i j := by
    rw [entry_base]
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact axis_up i.val j.val x.val
  hy i j := by
    rw [entry_base]
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact axis_down i.val j.val x.val
  xy i j := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    have t := up_down i j x.property
    split <;> rename_i b
    · rw [ite_eq_left b] at t; exact t
    rw [ite_eq_right b] at t; exact t

theorem stable_stratum (K : Type*) [Field K] (A : Datum ι) (o : ι) (n : ℤ) :
    (system K A o).Stable (stratum K A o n) where
  x i _ m := up_block (· = n) i (stratum_iff.mp m)
  y i _ m := down_block (· = n) i (stratum_iff.mp m)

theorem Realisation.action {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CharZero K] [FiniteDimensional K L] (R : Realisation V A o) (b : R.Independent)
    (s : Chevalley K (A.base o) L) (c : LinearIndependent K s.H) (g : s.generated = ⊤) :
    ∃ ρ : L →ₗ⁅K⁆ End K (upper K A o), s.Matches (system K A o) ρ :=
  s.local_extension _ (R.positive_base b) c g (stratum K A o)
    (R.finite_stratum K b) (stable_stratum K A o) (strata_total K A o)

end QINilpotent.PaperII.Serre
