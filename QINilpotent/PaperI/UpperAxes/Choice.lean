module

public import QINilpotent.PaperI.UpperAxes.Plan

/-! Selecting the finite comparison list using the isotropic stage, with no choice of a symplectic basis or complementary passive lifts. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace

variable {ι κ Λ : Type} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {τ : U →ₗ[ℝ] Dual ℝ U} [Fintype ι] [DecidableEq ι] {A : Diagonal T ι}
variable [FiniteDimensional ℝ U]

theorem spanning (B : Submodule ℝ U) :
    ∃ (n : ℕ) (f : Fin n → U), Submodule.span ℝ (range f) = B := by
  let b := finBasis ℝ B
  refine ⟨_,B.subtype ∘ b,?_⟩
  have E := Submodule.map_span B.subtype (range b)
  rw [b.span_eq,Submodule.map_subtype_top,← Set.range_comp] at E
  exact E.symm

theorem select (K : Submodule ℝ U) (le : K ≤ T.common) (iso : K ≤ orth τ K)
    (skew : ∀ x y, τ x y = -τ y x) (clean : ∀ i y, τ (A.e i) y = 0) :
    ∃ n l : ℕ, ∃ P : Plan A τ (Fin n) (Fin l), P.K = K := by
  obtain ⟨y,hy,zero,choice⟩ := time_exists A skew clean
  obtain ⟨n,big,span⟩ := spanning (plus τ T.common K)
  obtain ⟨l,small,full⟩ := spanning T.common
  have mode : ∃ w : Bool, (w = true → ∃ i, A.p i y ≠ 0) ∧
      (w = false → y ∈ T.common ∧ ∀ x, τ x y = -∑ i, A.p i x) := by
    rcases choice with h|h
    · exact ⟨true,fun _ => h,by simp⟩
    exact ⟨false,by simp,fun _ => h⟩
  obtain ⟨w,hit,heat⟩ := mode
  exact ⟨n,l,⟨K,le,iso,clean,skew,y,hy,zero,w,hit,heat,big,small,span,full⟩,rfl⟩

end QINilpotent.PaperI.Upper
