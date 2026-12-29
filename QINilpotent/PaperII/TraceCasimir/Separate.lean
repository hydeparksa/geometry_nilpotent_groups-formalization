module

public import QINilpotent.PaperII.TraceCasimir.Reduction

/-! Invariant functionals separate fixed vectors. Induction uses only restriction to an equivariant image and the integral weights of the simple coroots. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {F G : End K W} {x y : W}
attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι : Type*} [DecidableEq ι] {A : Datum ι} (t : Chevalley K A (End K W))

namespace Chevalley

theorem range_stable (c : ∀ a ∈ t.generated, Commute F a) : t.Stable F.range where
  x i := by
    rintro _ ⟨v,rfl⟩
    exact ⟨_,DFunLike.congr_fun (c _ (t.X_mem i)).eq v⟩
  y i := by
    rintro _ ⟨v,rfl⟩
    exact ⟨_,DFunLike.congr_fun (c _ (t.Y_mem i)).eq v⟩

theorem separate [CharZero K] [Fintype ι] (p : PositiveDatum A)
    {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (t : Chevalley K A (End K W)) (d : ∀ i, IntegralWeights (t.H i))
    {x : W} (m : t.Stationary x) (n : x ≠ 0) :
    ∃ φ : W →ₗ[K] K, φ x ≠ 0 ∧ ∀ i y, φ (t.X i y) = 0 ∧ φ (t.Y i y) = 0 := by
  by_cases q : Nontrivial t.generated
  · obtain ⟨P,e,b,c⟩ := t.reduce_fixed p d q m
    let r := t.range_stable c
    let T := t.restrict r
    have H (i : ι) : IntegralWeights (T.H i) := by
      apply (d i).image P.rangeRestrict P.surjective_rangeRestrict
      intro y
      exact Subtype.ext (DFunLike.congr_fun (c _ (t.H_mem i)).eq.symm y)
    have S : T.Stationary (P.rangeRestrict x) := by
      intro i
      constructor
      · apply Subtype.ext
        change t.X i (P x) = 0
        rw [e,(m i).1]
      · apply Subtype.ext
        change t.Y i (P x) = 0
        rw [e,(m i).2]
    have z : P.rangeRestrict x ≠ 0 := fun h =>
      n (e.symm.trans (congrArg (fun y : P.range => y.val) h))
    obtain ⟨ψ,k,l⟩ := separate p T H S z
    refine ⟨ψ.comp P.rangeRestrict,k,fun i y => ?_⟩
    have a : P.rangeRestrict (t.X i y) = T.X i (P.rangeRestrict y) :=
      Subtype.ext (DFunLike.congr_fun (c _ (t.X_mem i)).eq y)
    have g : P.rangeRestrict (t.Y i y) = T.Y i (P.rangeRestrict y) :=
      Subtype.ext (DFunLike.congr_fun (c _ (t.Y_mem i)).eq y)
    rw [LinearMap.comp_apply,LinearMap.comp_apply,a,g]
    exact l i _
  have sub : Subsingleton t.generated := not_nontrivial_iff_subsingleton.mp q
  have z (a : End K W) (h : a ∈ t.generated) : a = 0 :=
    congrArg (fun y : t.generated => y.val) (sub.elim (⟨a,h⟩ : t.generated) 0)
  have ex : ∃ φ : W →ₗ[K] K, φ x ≠ 0 := by
    by_contra! w
    exact n ((Module.bijective_dual_eval K W).1 (LinearMap.ext (fun φ => by
      rw [map_zero]; exact w φ)))
  obtain ⟨φ,k⟩ := ex
  exact ⟨φ,k,fun i y => by simp [z _ (t.X_mem i),z _ (t.Y_mem i)]⟩
termination_by finrank K W
decreasing_by exact Submodule.finrank_lt b

end Chevalley

end QINilpotent.PaperII.Serre
