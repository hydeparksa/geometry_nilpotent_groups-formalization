module

public import QINilpotent.PaperII.SerreQuotient.Equivariance

/-! The image of the first ordinary layer contains the irreducible generating module, hence the whole map is onto. -/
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

variable [Fintype ι] {ρ : L →ₗ⁅K⁆ End K (upper K A o)} {π : upper K A o →ₗ⁅K⁆ M}

theorem contains_one (g : s.generated = ⊤) (m : s.Matches (system K A o) ρ)
    (a : π ⟨_,top_letter K A o⟩ = B.x) (f : ∀ z x, τ z (π x) = π (ρ z x)) :
    B.one ≤ (stratum K A o 1).map π.toLinearMap := by
  let N := (stratum K A o 1).map π.toLinearMap
  have t : B.x ∈ N := by
    refine ⟨⟨_,top_letter K A o⟩,stratum_iff.mpr ?_,a⟩
    exact mem_block (p := fun d => d o = 1) (by simp) (letter_mem K (gen K A) o)
  have st : ∀ z, ∀ y ∈ N, τ z y ∈ N := by
    rintro z _ ⟨x,b,rfl⟩
    exact ⟨ρ z x,s.invariant _ g m (stable_stratum _ _ _ _) z x b,(f z x).symm⟩
  have e := B.simple (B.one ⊓ N) inf_le_left
    (fun z y b => ⟨B.stable z y b.1,st z y b.2⟩)
    ((Submodule.ne_bot_iff _).mpr ⟨B.x,⟨B.mem,t⟩,B.ne⟩)
  exact e.trans inf_le_right

theorem onto (g : s.generated = ⊤) (m : s.Matches (system K A o) ρ)
    (a : π ⟨_,top_letter K A o⟩ = B.x) (f : ∀ z x, τ z (π x) = π (ρ z x)) :
    Function.Surjective π := by
  apply π.range_eq_top.mp
  apply top_unique
  rw [← B.generates,LieSubalgebra.lieSpan_le]
  intro y b
  obtain ⟨x,_,e⟩ := B.contains_one g m a f b
  exact ⟨x,e⟩

end Highest

end QINilpotent.PaperII.Serre
