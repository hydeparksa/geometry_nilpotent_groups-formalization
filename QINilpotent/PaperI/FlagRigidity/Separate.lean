module

public import QINilpotent.PaperI.FlagRigidity.Noetherian

/-! If a polynomial localises each value on a fixed incidence pattern, only finitely many values can occur. -/
@[expose] public section
namespace QINilpotent.PaperI.Flag
open Module Set

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {ι κ δ : Type*}

theorem finite_separated [Finite ι] (code : κ → ι) (x : κ → E) (y : κ → δ)
    (h : ∀ i, ∃ f : E → ℝ, PolynomialMap f ∧ f (x i) ≠ 0 ∧
      ∀ j, code j = code i → f (x j) ≠ 0 → y j = y i) : (Set.range y).Finite := by
  classical
  choose f hf nz sep using h
  let K := fun a => {i : κ // code i = a}
  have t (a : ι) : (Set.range fun i : K a => y i.val).Finite := by
    obtain ⟨S,u,v⟩ := finite_tests (fun i : K a => f i.val) (fun i => hf i.val)
    refine (u.image (fun i : K a => y i.val)).subset ?_
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,s,n⟩ : ∃ j ∈ S, f j.val (x i.val) ≠ 0 := by
      by_contra! p
      exact nz i.val (v _ p i)
    exact ⟨j,s,(sep j.val i.val (i.property.trans j.property.symm) n).symm⟩
  refine (Set.finite_iUnion t).subset ?_
  rintro _ ⟨i,rfl⟩
  exact mem_iUnion.mpr ⟨code i,⟨⟨i,rfl⟩,rfl⟩⟩

end QINilpotent.PaperI.Flag
