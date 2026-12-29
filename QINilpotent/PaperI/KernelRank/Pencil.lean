module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Ranks along a pencil of real linear maps. We only need the open
condition that a given rank is attained or exceeded. This avoids any
choice of bases for moving kernels. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Module Filter Topology


namespace Kernels

variable {Q U W V : Type*} [AddCommGroup Q] [Module ℝ Q]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ U] in
theorem rank_along (f g : U →ₗ[ℝ] W) :
    ∀ᶠ t : ℝ in 𝓝 0, finrank ℝ f.range ≤ finrank ℝ (f + t • g).range := by
  let b := Module.finBasis ℝ f.range
  let E := (Module.finBasis ℝ W).equivFun
  have lift (j : Fin (finrank ℝ f.range)) : ∃ x, f x = (b j).val := (b j).property
  choose v hv using lift
  let A (t : ℝ) (j : Fin (finrank ℝ f.range)) := E ((f+t • g) (v j))
  have reg : Continuous A := by
    apply continuous_pi
    intro j
    simp only [A,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul]
    fun_prop
  have ind : LinearIndependent ℝ (A 0) := by
    have e : A 0 = E.toLinearMap ∘ (f.range.subtype ∘ b) := by
      funext j
      simp only [A,zero_smul,add_zero,hv]
      rfl
    rw [e]
    exact (b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr f.range.subtype_injective)).map'
      _ (LinearMap.ker_eq_bot.mpr E.injective)
  filter_upwards [reg.continuousAt.eventually ind.eventually] with t ht
  have lt : LinearIndependent ℝ (fun j => (f + t • g).rangeRestrict (v j)) :=
    LinearIndependent.of_comp (E.toLinearMap.comp (f + t • g).range.subtype) ht
  simpa only [Fintype.card_fin] using lt.fintype_card_le_finrank

def Generic (B : Q →ₗ[ℝ] U →ₗ[ℝ] W) (q : Q) : Prop :=
  ∀ r : Q, finrank ℝ (B r).range ≤ finrank ℝ (B q).range

variable (B : Q →ₗ[ℝ] U →ₗ[ℝ] W)

omit [FiniteDimensional ℝ W] in
theorem generic_exists : ∃ q, Generic B q := by
  let rank := fun q => finrank ℝ (B q).range
  have small : (range rank).Finite := (finite_Iic (finrank ℝ U)).subset
    (by rintro _ ⟨q,rfl⟩; exact (B q).finrank_range_le)
  obtain ⟨n,⟨q,rfl⟩,max⟩ := (range rank).exists_max_image id small (range_nonempty rank)
  exact ⟨q,fun r => max _ (mem_range_self r)⟩

omit [FiniteDimensional ℝ U] in
theorem Generic.along {q : Q} (h : Generic B q) (r : Q) :
    ∀ᶠ t : ℝ in 𝓝 0, Generic B (q+t • r) := by
  filter_upwards [rank_along (B q) (B r)] with t ht
  intro u
  rw [map_add,map_smul]
  exact (h u).trans ht

end Kernels

end QINilpotent.PaperI
