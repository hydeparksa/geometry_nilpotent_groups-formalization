module

public import QINilpotent.PaperII.AuditEuler.Differential

/-! The determinant integral is the alternating sum of invariant Betti numbers for any compact group of Lie algebra automorphisms preserving a positive grading. No generation assumption on the first stratum is needed. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit
open Module MeasureTheory Measure Filter Topology Set Forms Homology Euler Koszul Short.Exterior
open scoped RealInnerProductSpace

variable {L C : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [FiniteDimensional ℝ L] {B : L →ₗ[ℝ] Module.End ℝ L}
    {W : ℕ → Submodule ℝ L} [Group C] [TopologicalSpace C] {A : LinearAction C L}
    {n : ℕ}

structure Positive (B : L →ₗ[ℝ] Module.End ℝ L) (W : ℕ → Submodule ℝ L)
    (A : LinearAction C L) : Prop where
  skew : ∀ x y, B x y = -B y x
  jacobi : ∀ x y z, B x (B y z) - B y (B x z) = B (B x y) z
  total : ⨆ j, W j = ⊤
  direct : iSupIndep W
  bracket : ∀ ⦃j k⦄, ∀ x ∈ W j, ∀ y ∈ W k, B x y ∈ W (j+k+1)
  lie : ∀ g x y, A.act g (B x y) = B (A.act g x) (A.act g y)
  grade : ∀ g j x, x ∈ W j → A.act g x ∈ W j

namespace Positive

noncomputable def boundary (B : L →ₗ[ℝ] Module.End ℝ L) (n : ℕ) :
    Chain L (n+1) →ₗ[ℝ] Chain L n where
  toFun x := x.comp (cochain B n).toContinuousLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem boundary_natural {P : L →L[ℝ] L} (p : ∀ x y, P (B x y) = B (P x) (P y))
    (x : Chain L (n+1)) :
    boundary B n (pushChain P _ x) = pushChain P _ (boundary B n x) := by
  apply ContinuousLinearMap.ext
  intro α
  exact congrArg x (natural p α)

variable (h : Positive B W A)

noncomputable def complex : Differential A where
  d := boundary B
  first := by
    refine LinearMap.ext fun x => ContinuousLinearMap.ext fun α => ?_
    change x (cochain B 0 α) = 0
    rw [scalar,map_zero]
  square n := by
    rintro _ ⟨x,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply ContinuousLinearMap.ext
    intro α
    change x (cochain B (n+1) (cochain B n α)) = 0
    rw [nil h.skew h.jacobi,map_zero]
  natural _ g x := boundary_natural (h.lie g) x

variable [MeasurableSpace C] [BorelSpace C] [IsTopologicalGroup C] [CompactSpace C]
    (μ : Measure C) [IsHaarMeasure μ] [IsProbabilityMeasure μ]

theorem euler : A.eulerIntegral μ = 1 + ∑ n ∈ Finset.range (finrank ℝ L),
    (-1:ℝ)^(n+1) * (h.complex.betti n : ℝ) :=
  h.complex.euler μ

end Positive
end QINilpotent.PaperII.Audit
