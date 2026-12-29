module

public import QINilpotent.PaperII.ShortExterior.Positive

/-! Acyclicity in all positive exterior degrees follows by inverting dA on the space of cocycles. -/
@[expose] public section
namespace QINilpotent.PaperII.Short.Exterior
open Module Koszul
open scoped RealInnerProductSpace
variable {U W I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [Fintype I] {n k : ℕ}
    {X R : U →ₗ[ℝ] Module.End ℝ W} {b : OrthonormalBasis I ℝ U}
    {C : U →ₗ[ℝ] Module.End ℝ U} {A B : Module.End ℝ U}

variable {J : Type*} [Fintype J] {K : J → Module.End ℝ U} {M : J → Module.End ℝ W}
    {E : I → Module.End ℝ W} {f : Alt U W k} {r : I → ℕ}


structure Test (b : OrthonormalBasis I ℝ U) (C : U →ₗ[ℝ] Module.End ℝ U)
    (X R : U →ₗ[ℝ] Module.End ℝ W) (S : ∀ k, Submodule ℝ (Alt U W k)) : Prop where
  comp : Compatible R C
  descend : ∀ k, ∀ f ∈ S (k+1), down b X k f ∈ S k
  ascend : ∀ k, ∀ f ∈ S k, d R C k f ∈ S (k+1)
  closed : ∀ k, ∀ f ∈ S (k+1), d R C (k+1) f = 0 → d R C k (down b X k f) = 0 → f = 0

variable [FiniteDimensional ℝ U] [FiniteDimensional ℝ W]
    {S : ∀ k, Submodule ℝ (Alt U W k)}

namespace Test

theorem exact_at (a : Test b C X R S) (k : ℕ) :
    (S k).map (d R C k) = S (k+1) ⊓ LinearMap.ker (d R C (k+1)) := by
  let Z := S (k+1) ⊓ LinearMap.ker (d R C (k+1))
  have g : ∀ f ∈ S k, d R C k f ∈ Z :=
    fun f h => ⟨a.ascend _ _ h,LinearMap.mem_ker.mpr (square a.comp f)⟩
  let L := ((d R C k).comp (down b X k)).restrict (p := Z)
    (fun f h => g _ (a.descend _ _ h.1))
  have t : Function.Injective L := LinearMap.ker_eq_bot.mp
    (LinearMap.ker_eq_bot'.mpr (fun f hf =>
      Subtype.ext (a.closed _ _ f.property.1 (LinearMap.mem_ker.mp f.property.2)
        (congrArg Subtype.val hf))))
  apply le_antisymm (Submodule.map_le_iff_le_comap.mpr fun _ => g _)
  intro f h
  obtain ⟨y,e⟩ := LinearMap.surjective_of_injective t ⟨f,h⟩
  exact ⟨_,a.descend _ _ y.property.1,congrArg Subtype.val e⟩

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ W] in
theorem exact_zero (C : U →ₗ[ℝ] Module.End ℝ U) (t : Trivial R S) :
    S 0 ⊓ LinearMap.ker (d R C 0) = ⊥ := by
  apply bot_unique
  intro f h
  apply (Submodule.mem_bot ℝ).mpr
  apply t _ h.1
  intro v u
  have t₀ := DFunLike.congr_fun (LinearMap.mem_ker.mp h.2) (Matrix.vecCons u v)
  simpa only [d_zero,up_cons,Finset.univ_eq_empty,Finset.sum_empty,sub_zero,zero_apply] using t₀

end Test

end QINilpotent.PaperII.Short.Exterior
