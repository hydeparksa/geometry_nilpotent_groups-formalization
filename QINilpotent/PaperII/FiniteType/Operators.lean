module

public import QINilpotent.PaperII.FiniteType.Fibres

/-! Paper II §2, red:module. If Y is a central family of operators and
the module is finite over Y, it suffices to study finite-dimensional
quotients on which Y acts by scalars. -/
@[expose] public section
namespace QINilpotent.PaperII.FiniteType
open Module

variable {ι κ M : Type*} [AddCommGroup M] [Module ℂ M]

def Stable (X : ι → End ℂ M) (N : Submodule ℂ M) : Prop :=
  ∀ i x, x ∈ N → X i x ∈ N

def scalarTest (X : ι → End ℂ M) (Y : κ → End ℂ M) : Prop :=
  ∀ N : Submodule ℂ M, N ≠ ⊤ → FiniteDimensional ℂ (M ⧸ N) → Stable X N →
    ∀ c : κ → ℂ, (∀ j x, N.mkQ (Y j x) = c j • N.mkQ x) → ∀ j, c j = 0

def operatorAlgebra (Y : κ → End ℂ M) : Subalgebra ℂ (End ℂ M) :=
  Algebra.adjoin ℂ (Set.range Y)

def operator (Y : κ → End ℂ M) (j : κ) : operatorAlgebra Y :=
  ⟨Y j,Algebra.subset_adjoin (Set.mem_range_self j)⟩

theorem operators_generate (Y : κ → End ℂ M) :
    Algebra.adjoin ℂ (Set.range (operator Y)) = ⊤ := by
  have eq : Set.range (operator Y) = (Subtype.val : operatorAlgebra Y → End ℂ M) ⁻¹' Set.range Y := by
    ext a
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨j,rfl⟩
    · rintro ⟨j,hj⟩
      exact ⟨j,Subtype.ext hj⟩
  rw [eq]
  exact Algebra.adjoin_adjoin_coe_preimage

open scoped IsMulCommutative

theorem stable_relations {X : ι → End ℂ M} {Y : κ → End ℂ M}
    (comm : ∀ i j, Commute (X i) (Y j)) [IsMulCommutative (operatorAlgebra Y)]
    (I : Ideal (operatorAlgebra Y)) : Stable X (relations I M) := by
  intro i x hx
  change x ∈ I • (⊤ : Submodule (operatorAlgebra Y) M) at hx
  change X i x ∈ I • (⊤ : Submodule (operatorAlgebra Y) M)
  refine Submodule.smul_induction_on
    (p := fun v => X i v ∈ I • (⊤ : Submodule (operatorAlgebra Y) M)) hx ?_ ?_
  · intro a ha v _
    have h : Commute (X i) a.val :=
      Algebra.commute_of_mem_adjoin_of_forall_mem_commute a.property
        (by rintro _ ⟨j,rfl⟩; exact comm i j)
    have eq : X i (a • v) = a • X i v := LinearMap.congr_fun h.eq v
    rw [eq]
    exact Submodule.smul_mem_smul ha Submodule.mem_top
  · intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy

theorem finite_of_scalar_test {X : ι → End ℂ M} {Y : κ → End ℂ M} [Finite κ]
    (comm : ∀ i j, Commute (X i) (Y j)) (pair : ∀ i j, Commute (Y i) (Y j))
    (fg : Module.Finite (operatorAlgebra Y) M) (test : scalarTest X Y) :
    FiniteDimensional ℂ M := by
  have : IsMulCommutative (operatorAlgebra Y) := Algebra.isMulCommutative_adjoin ℂ
    (by rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _; exact pair i j)
  have gen := operators_generate Y
  have small := Set.finite_range (operator Y)
  have : Algebra.FiniteType ℂ (operatorAlgebra Y) := ⟨Subalgebra.fg_def.mpr ⟨_,small,gen⟩⟩
  suffices FiniteDimensional ℂ (operatorAlgebra Y) from Module.Finite.trans (operatorAlgebra Y) M
  apply finite_of_vanishing small gen
  intro I hI
  choose c hc using fun j => residue I (operator Y j)
  have vanish := test (relations I M) (relations_ne_top hI.ne_top)
    (finite_fibre I) (stable_relations comm I) c (fun j x => scalar_on_fibre (hc j) x)
  rintro _ ⟨j,rfl⟩
  simpa only [vanish,map_zero,sub_zero] using! hc j

end QINilpotent.PaperII.FiniteType
