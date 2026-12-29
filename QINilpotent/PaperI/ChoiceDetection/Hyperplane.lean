module

public import QINilpotent.PaperI.ChoiceDetection.Direction

/-! Successive restriction of the test space. Normalisation takes place only in auxiliary coordinates. -/
@[expose] public section
namespace QINilpotent.PaperI.Choices
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

variable {ι W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
variable (after : ℕ → ι → Prop) (read : ι → Dual ℝ W) (C : Submodule ℝ W)
    (late : ∀ i j x, i ≤ j → after j x → after i x)
    (large : ∀ v ∉ C, ∀ n : ℕ, ∃ x, after n x ∧ (n : ℝ) < |read x v|)

include late large in
theorem hyperplane (U : Submodule ℝ W) (bad : ¬ U ≤ C) :
    ∃ B : Submodule ℝ W, B < U ∧ ∃ x : ℕ → ι, (∀ n, after n (x n)) ∧
      ∀ v ∈ U, v ∉ B → Tendsto (fun n => |read (x n) v|) atTop atTop := by
  obtain ⟨v,hv,fail⟩ := Set.not_subset.mp bad
  choose x t l using large v fail
  let b := (finBasis ℝ U).equivFun
  let p (n : ℕ) := LinearMap.toContinuousLinearMap
    (((read (x n)).comp U.subtype).comp b.symm.toLinearMap)
  have bd (n : ℕ) (u : U) : p n (b u) = read (x n) (u : W) := by
    change read (x n) (b.symm (b u) : U) = _
    rw [b.symm_apply_apply]
  obtain ⟨q,nz,φ,inc,lim⟩ := direction p (b ⟨v,hv⟩) (by intro n; rw [bd]; exact l n)
  let a := q.toLinearMap.comp b.toLinearMap
  let B := (LinearMap.ker a).map U.subtype
  refine ⟨B,⟨?_,?_⟩,x ∘ φ,fun n => late n (φ n) _ (inc.id_le n) (t _),?_⟩
  · rintro _ ⟨y,_,rfl⟩
    exact y.property
  · intro h
    apply nz
    ext z
    obtain ⟨u,hu,eq⟩ := h (b.symm z).property
    have e : u = b.symm z := Subtype.ext eq
    change a u = 0 at hu
    rw [e] at hu
    change q (b (b.symm z)) = 0 at hu
    rw [b.apply_symm_apply] at hu
    exact hu
  intro w hw h
  have hn : q (b ⟨w,hw⟩) ≠ 0 := fun he => h ⟨⟨w,hw⟩,he,rfl⟩
  simpa only [bd,Function.comp_apply] using lim _ hn

end QINilpotent.PaperI.Choices
