module

public import QINilpotent.PaperII.ShortSigned.Endleaf

/-! The exact coset statement of short:endleaf. The non-zero signed image supplies a point over every value of the projection. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit
open Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Weak Admissible Fibres Stratified
variable {G L V : Type*}
    [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [LocallyCompactSpace G] {B : G ≃ G}
    {J K : ℝ≥0} {A : G →* G} {F : G → G} {C : ℝ}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] [FiniteDimensional ℝ V]
    {s W U : Set G} {a : ℝ}
    {N M E : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : ExpChart N M} {j : E →ₗ[ℝ] M} {D' : Dilations N} {c' : ℕ}
    {Q : Stratified d D' j c'} [LocallyCompactSpace N] [IsIsometricSMul N N]
    {π : N →* G} {ι : G →* N} {f u : G → N} {k l : ℝ≥0}

theorem endleaf_coset (hf : LocallyLipschitz f) (emb : IsEmbedding f)
    (hi : Continuous ι) (li : LocallyLipschitz (ι ∘ F))
    (n : Contributes μ e D F s) (w : Law H μ F s) (g : ProperGrowth F)
    (t : ∀ᵐ x ∂μ, x ∈ s →
      diff e i (Q.horizontal.p ∘ f) x = diff e i (Q.horizontal.p ∘ (ι ∘ F)) x) :
    Function.Surjective F ∧ ∃ n : N, range f = {m | n⁻¹ * m ∈ ι.range} := by
  obtain ⟨_,u⟩ := n.fibre w g (label_local (Q := Q) hf li)
    (label_derivative (H := H) hf li t)
  have onto : Function.Surjective F := by
    intro y
    obtain ⟨x,hx,_⟩ := u y
    exact ⟨x,hx⟩
  obtain ⟨z,hz⟩ := Short.endleaf hf emb hi li n w g t
  refine ⟨onto,z,Set.ext fun a => ⟨?_,?_⟩⟩
  · rintro ⟨x,rfl⟩
    exact ⟨F x,by rw [hz,inv_mul_cancel_left]⟩
  · rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := onto y
    exact ⟨x,by rw [hz,hy,mul_inv_cancel_left]⟩

end QINilpotent.PaperII.Audit
