module

public import QINilpotent.PaperI.UpperForm.Dual

/-! Both choices of the time marking follow from a single annihilator computation on the passive space. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace

variable {U : Type*} [AddCommGroup U] [Module ℝ U]
    {F : Submodule ℝ U → Submodule ℝ U} {S : Submodule ℝ U} {τ : U →ₗ[ℝ] Dual ℝ U}
variable {C J : Submodule ℝ U} {l : Dual ℝ U}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Triple U ℝ} (A : Diagonal T ι)
    (skew : ∀ x y, τ x y = -τ y x) (clean : ∀ i y, τ (A.e i) y = 0)

def Time (τ : U →ₗ[ℝ] Dual ℝ U) (y : U) : Prop :=
  y ∈ T.first ∧ y ∈ orth τ T.common ∧
    ((∃ i, A.p i y ≠ 0) ∨ (y ∈ T.common ∧ ∀ x, τ x y = -∑ i, A.p i x))

include skew clean in
theorem time_exists [FiniteDimensional ℝ U] : ∃ y, Time A τ y := by
  by_cases yes : ∃ y ∈ T.first ⊓ orth τ T.common, ∃ i, A.p i y ≠ 0
  · obtain ⟨y,hy,h⟩ := yes
    exact ⟨_,hy.1,hy.2,Or.inl h⟩
  let l : Dual ℝ U := -(∑ i, A.p i)
  have hl : T.first ⊓ orth τ T.common ≤ LinearMap.ker l := by
    intro x hx
    have hz (i : ι) : A.p i x = 0 := by
      by_contra h
      exact yes ⟨x,hx,i,h⟩
    simp [LinearMap.mem_ker,l,LinearMap.sum_apply,hz]
  obtain ⟨y,hy,h⟩ := read_exists hl
  have zero : y ∈ orth τ T.common := by
    apply mem_orth.mpr
    intro x hx
    rw [skew,← h x (T.common_le_first hx)]
    simp [l,LinearMap.sum_apply,((A.common x).mp hx).2]
  refine ⟨_,T.common_le_first hy,zero,Or.inr ⟨hy,fun x => ?_⟩⟩
  have hh : τ.flip y = l := by
    refine sub_eq_zero.mp (LinearMap.ext fun v => ?_)
    have hk : ∀ u ∈ T.first, (τ.flip y - l) u = 0 := fun u hu =>
      sub_eq_zero.mpr (h u hu).symm
    rw [regular_expansion A _ hk]
    simp [clean,l,LinearMap.sum_apply,A.pe]
  simpa only [l,LinearMap.neg_apply,LinearMap.sum_apply,LinearMap.flip_apply] using
    LinearMap.congr_fun hh x

end QINilpotent.PaperI.Upper
