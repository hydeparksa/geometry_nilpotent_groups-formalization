module

public import QINilpotent.PaperII.SerreIdeal.System

/-! The action on the positive ideal is by derivations. Factorisation through a Lie embedding will also be used for the semidirect sum. -/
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

theorem factor {M N : Type*} [LieRing M] [LieAlgebra K M] [LieRing N] [LieAlgebra K N]
    (j : M →ₗ⁅K⁆ N) (f : L →ₗ⁅K⁆ N) (inj : Function.Injective j)
    (h : ∀ x, f x ∈ j.range) : ∃ g : L →ₗ⁅K⁆ M, ∀ x, j (g x) = f x := by
  choose g e using fun x => (j.mem_range (f x)).mp (h x)
  let m : L →ₗ⁅K⁆ M := {
    toFun := g
    map_add' := fun x y => inj (by rw [e,map_add,map_add,e,e])
    map_smul' := fun t x => inj (by simp [e])
    map_lie' := fun {x y} => inj (by rw [e,f.map_lie,j.map_lie,e,e]) }
  exact ⟨m,e⟩

noncomputable def upDer (K : Type*) [Field K] (A : Datum ι) (i : Node o) :
    LieDerivation K (upper K A o) (upper K A o) where
  toLinearMap := up K A i
  leibniz' x y := by
    apply Subtype.ext
    change ⁅gen K A i.val,⁅x.val,y.val⁆⁆ =
      ⁅x.val,⁅gen K A i.val,y.val⁆⁆ - ⁅y.val,⁅gen K A i.val,x.val⁆⁆
    rw [leibniz_lie,sub_eq_add_neg,lie_skew,add_comm]

noncomputable def downDer (K : Type*) [Field K] (A : Datum ι) (i : Node o) :
    LieDerivation K (upper K A o) (upper K A o) where
  toLinearMap := down K A i
  leibniz' x y := by
    apply Subtype.ext
    change (lowering K A i.val).value ⁅x.val,y.val⁆ =
      ⁅x.val,(lowering K A i.val).value y.val⁆ - ⁅y.val,(lowering K A i.val).value x.val⁆
    rw [Variation.rule,coeff_upper i x.property,coeff_upper i y.property,
      zero_smul,zero_smul,add_zero,sub_zero,sub_eq_add_neg,lie_skew]

theorem derivations (s : Chevalley K (A.base o) L) (g : s.generated = ⊤)
    {ρ : L →ₗ⁅K⁆ End K (upper K A o)} (m : s.Matches (system K A o) ρ) :
    ∃ D : L →ₗ⁅K⁆ LieDerivation K (upper K A o) (upper K A o),
    ∀ x, (D x).toLinearMap = ρ x := by
  let j := LieDerivation.toLinearMapLieHom K (upper K A o)
  apply factor j ρ (LieDerivation.toLinearMapLieHom_injective _ _)
  refine s.induction g (fun x => ρ x ∈ j.range) ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    rw [m.x]
    exact ⟨upDer K A i,rfl⟩
  · intro i
    rw [m.y]
    exact ⟨downDer K A i,rfl⟩
  · rw [map_zero]; exact j.range.zero_mem
  · intro x y a b
    rw [map_add]; exact j.range.add_mem a b
  · intro t x a
    rw [map_smul]; exact j.range.smul_mem t a
  · intro x y a b
    rw [ρ.map_lie]; exact j.range.lie_mem a b

end QINilpotent.PaperII.Serre
