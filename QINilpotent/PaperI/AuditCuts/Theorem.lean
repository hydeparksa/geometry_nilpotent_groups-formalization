module

public import QINilpotent.PaperI.AuditCuts.Formula
public import QINilpotent.PaperI.AuditModel.Algebra

/-! Paper I, marked rigidity with the scalar projections, ordinary layer maps, velocity integrals and single limit extension appearing in the introduction. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull.RegularHull
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling
universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {G H M : Type*} [Group G] [MetricSpace G]
    [Group H] [MetricSpace H] [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M}
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (T : RegularHull μ e d)
    {P : ℕ → Hilbert μ →L[ℝ] Hilbert μ}
variable [IsIsometricSMul H H] [IsTopologicalGroup H] [FiniteDimensional ℝ M]
    {m : ℕ} (D : CentralFiltration d m)
    [FiniteDimensional ℝ L] [IsIsometricSMul G G] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c)
    (u : Subdivision G) (v : Subdivision H)
universe w
variable (FR : Estimates.Heat.Input.{0,w})

omit [IsIsometricSMul H H] [IsTopologicalGroup H] [FiniteDimensional ℝ M]
    [IsIsometricSMul G G] in
include C in
theorem projections : ∃ P, ScalarCuts e T.shift.koopman P :=
  exists_scalarCuts C T.shift.stationary T.strong

include C D u v FR in
theorem marked_rigidity (hP : ScalarCuts e T.shift.koopman P)
    (p : M →ₗ[ℝ] V) (q : M →ₗ[ℝ] W)
    (onto : Function.Surjective p) (ker : p.ker = series D 1)
    (γ : V →ₗ[ℝ] V →ₗ[ℝ] W) (br : ∀ x y, q (d.ad x y) = γ (p x) (p y)) :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    let _ := ExpChart.lieRing C.smooth
    let _ := ExpChart.lieAlgebra C.smooth
    (∃! z, T.Primitive P p z) ∧
    ∀ z, T.Primitive P p z →
      ∀ (U : Submodule ℝ (ℕ → ℝ)) (F : U →ₗ[ℝ] ℝ), converging ≤ U →
      (∀ (a : U) (t : ℝ), Tendsto (a : ℕ → ℝ) atTop (𝓝 t) → F a = t) →
      ∀ dom : ∀ a (f : W →ₗ[ℝ] ℝ), (fun j => f (T.secondSeq p q γ z j a)) ∈ U,
        ∃ B : L ≃ₗ⁅ℝ⁆ M, (∀ a, p (B a) = T.firstMark p a) ∧
          ∀ a (f : W →ₗ[ℝ] ℝ), f (q (B a)) = F ⟨_,dom a f⟩ := by
  let O := ordinary_of_maps D p q γ br onto ker
  obtain ⟨θ,eq,_,h⟩ := T.th_main (V := V) (W := W) v D C u FR
  obtain ⟨hz,k⟩ := h _ (hP.common T.shift.stationary C.smooth) O onto
    (fun y hy => by rw [← ker]; exact hy)
  refine ⟨?_,?_⟩
  · obtain ⟨z,ht,hu⟩ := hz
    exact ⟨z,(T.primitive_iff eq O hP z).mpr ht,
      fun z' hz' => hu _ ((T.primitive_iff eq O hP z').mp hz')⟩
  intro z hz U F sub lim dom
  have act := k z ((T.primitive_iff eq O hP z).mp hz) U F sub lim
  simp_rw [← T.secondSeq_eq eq O] at act
  obtain ⟨B,hB,kB⟩ := act dom
  exact ⟨B,fun a => (hB a).trans (T.firstMark_eq eq p a).symm,kB⟩

end QINilpotent.PaperI.Hull.RegularHull
