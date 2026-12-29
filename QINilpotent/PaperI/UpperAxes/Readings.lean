module

public import QINilpotent.PaperI.UpperAxes.Ray

/-! The full auxiliary readings and the visible rows control the two projections by linearity. -/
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

theorem projection_in (A : Diagonal T ι) {D : Submodule ℝ (Dual ℝ U)}
    (x : ∀ i, A.x i ∈ D) (p : ∀ i, A.p i ∈ D)
    {J : Submodule ℝ U} (f : κ → U) (span : Submodule.span ℝ (range f) = J)
    (read : ∀ i, τ.flip (f i) ∈ D) (l : Dual ℝ U) :
    l.comp (project τ T.common J) ∈ D := by
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := D)]
  refine (Submodule.mem_dualAnnihilator _).mpr fun v hv => ?_
  have h := (Submodule.mem_dualCoannihilator _).mp hv
  have hc : v ∈ T.common := (A.common v).mpr ⟨fun i => h _ (x i),fun i => h _ (p i)⟩
  have ho : v ∈ orth τ J := by
    refine mem_orth.mpr fun y hy => ?_
    have he : J ≤ LinearMap.ker (τ v) := by
      rw [← span,Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      exact h _ (read i)
    exact he hy
  rw [LinearMap.comp_apply,project,outside_kill (show v ∈ T.common ⊓ orth τ J from ⟨hc,ho⟩),
    map_zero]

variable (P : Plan A τ κ Λ)
noncomputable def plusMap := project τ T.common (plus τ T.common P.K)

noncomputable def minusMap (T : Triple U ℝ) (τ : U →ₗ[ℝ] Dual ℝ U) :=
  project τ T.common T.common

omit [FiniteDimensional ℝ U] in
theorem Plan.high_pair (x y : U) :
    let Q := plusMap P
    let B := minusMap T τ
    τ x y = τ (Q x) (B y) + τ (B x) (Q y) - τ (Q x) (Q y) +
      τ (x-B x) y - τ (y-B y) x := hidden_pair P.skew P.hidden P.iso x y

end QINilpotent.PaperI.Upper
