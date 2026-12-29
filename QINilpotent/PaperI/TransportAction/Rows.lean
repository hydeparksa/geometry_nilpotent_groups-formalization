module

public import QINilpotent.PaperI.TransportAction.Nilpotent

/-! The transpose of the mark-and-bracket map, with its sign under the outer action. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

open scoped TensorProduct
open Detection

variable {U : Type*} [AddCommGroup U] [Module ℝ U]
    {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    (C : CentralFiltration e c)
    {r : L → Module.End ℝ U} {T : Triple U ℝ} {M : L →ₗ[ℝ] U}
    {A : Submodule ℝ U} {D : Submodule ℝ L}
    (stable : Stable r A) (ideal : e.ideal D)

noncomputable def target (T : Triple U ℝ) (M : L →ₗ[ℝ] U)
    (A : Submodule ℝ U) (D : Submodule ℝ L) : A ⊗[ℝ] D →ₗ[ℝ] Dual ℝ U :=
  TensorProduct.lift ((T.T.comp A.subtype).compl₂ (M.comp D.subtype))

theorem target_pure (T : Triple U ℝ) (M : L →ₗ[ℝ] U)
    (i : A) (Y : D) : target T M A D (i ⊗ₜ[ℝ] Y) = T.T i (M Y) := rfl

theorem flip_target {i : U} (hi : i ∈ A) {Y : L} (hy : Y ∈ D) :
    (T.T i).flip (M Y) ∈ LinearMap.range (target T M A D) := by
  refine ⟨-((⟨i,hi⟩ : A) ⊗ₜ[ℝ] (⟨Y,hy⟩ : D)),?_⟩
  rw [map_neg,target_pure]
  exact LinearMap.ext fun _ => (T.skew _ _ _).symm

variable (h : Compatible T r) (mark : ∀ X, ∀ Y ∈ D, M (e.ad X Y) = r X (M Y))

include h mark in
theorem target_act (X : L) (t : A ⊗[ℝ] D) :
    target T M A D (act stable ideal X t) = -(target T M A D t).comp (r X) := by
  induction t using TensorProduct.inductionOn with
  | tmul i Y =>
    rw [act_pure,map_add,target_pure,target_pure,target_pure]
    apply LinearMap.ext
    intro x
    change T.T (r X i) (M Y) x + T.T i (M (e.ad X Y)) x = -T.T i (M Y) (r X x)
    rw [mark _ _ Y.property]
    exact eq_neg_of_add_eq_zero_left (h.invariant _ _ _ _)
  | add s t a b =>
    rw [map_add,map_add,map_add,a,b,LinearMap.add_comp,neg_add]

include h mark stable ideal in
theorem target_stable (X : L) {l : Dual ℝ U} (hl : l ∈ LinearMap.range (target T M A D)) :
    l.comp (r X) ∈ LinearMap.range (target T M A D) := by
  obtain ⟨t,rfl⟩ := hl
  exact ⟨-act stable ideal X t,by rw [map_neg,target_act stable ideal h mark,neg_neg]⟩

end QINilpotent.PaperI.Transport
