module

public import QINilpotent.PaperII.SerreQuotient.Mixed

/-! The map out of the positive presentation restricts to a Lie homomorphism from its positive-degree ideal. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra
open LieAlgebra.SemiDirectSum

variable {K ι L M : Type*} [Field K] [LieRing L] [LieAlgebra K L] [LieRing M] [LieAlgebra K M]
    [DecidableEq ι] {A : Datum ι} {o : ι} {i j : Node o} {u v : Positive K A}
    {s : Chevalley K (A.base o) L} {τ : L →ₗ⁅K⁆ LieDerivation K M M}
attribute [local instance 100] LieRing.ofAssociativeRing
namespace Highest
variable (B : Highest A o s τ)

theorem relations [Fintype ι] [CharZero K] [FiniteDimensional K L]
    (p : PositiveDatum (A.base o)) (b : s.IsBasis) : Satisfies A B.images := by
  intro i j n
  by_cases a : i = o
  · subst i
    exact B.row_zero ⟨j,Ne.symm n⟩
  by_cases c : j = o
  · subst j
    exact B.column_zero p (b.generates p) ⟨i,a⟩
  let I : Node o := ⟨i,a⟩
  let J : Node o := ⟨j,c⟩
  have t := s.serreX b.regular I J (fun e => n (congrArg Subtype.val e))
  change iter (B.images I.val) ((A.base o).bond I J + 1) (B.images J.val) = 0
  rw [B.images_old,B.images_old,← map_iter,t,map_zero]

variable (h : Satisfies A B.images)

theorem lift_extra : lift K h (gen K A o) = inl τ B.x :=
  (lift_gen h o).trans B.images_extra

theorem lift_old (i : Node o) : lift K h (gen K A i.val) = inr τ (s.X i) :=
  (lift_gen h _).trans (B.images_old i)

theorem right_zero (k : u ∈ upper K A o) : projr τ (lift K h u) = 0 := by
  let f := (projr τ).comp (lift K h)
  have e : above K A o ≤ f.ker.toSubmodule := by
    refine above_le ?_ ?_
    · change projr τ (lift K h (gen K A o)) = 0
      rw [B.lift_extra,projr_inl_apply]
    intro i x m
    change f x = 0 at m
    change f ⁅gen K A i,x⁆ = 0
    rw [f.map_lie,m,lie_zero]
  exact e k

theorem quotient :
    ∃ π : upper K A o →ₗ⁅K⁆ M, ∀ x, inl τ (π x) = lift K h x.val := by
  apply factor (inl τ) ((lift K h).comp (upper K A o).incl) (inl_injective τ)
  intro x
  refine ⟨projl τ (lift K h x.val),?_⟩
  apply SemiDirectSum.ext
  · rfl
  exact (B.right_zero h x.property).symm

end Highest

end QINilpotent.PaperII.Serre
