module

public import QINilpotent.PaperII.ShortSigned.Label
public import QINilpotent.PaperII.Section.Domain

/-! Lemma short:endleaf. An admissible set with non-zero signed image and trivial graph forces the entire embedding to be a left coset. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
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

omit [IsIsometricSMul G G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [LocallyCompactSpace N] [IsIsometricSMul N N] in
theorem entire (e : ExpChart G L) (hf : IsEmbedding f) (hF : Continuous F)
    (hi : Continuous ι) {n : N}
    (h : ∀ y, ∃ x, F x = y ∧ f x = n * ι y) : ∀ x, f x = n * ι (F x) := by
  let T := {x | f x = n * ι (F x)}
  have c : IsClosed T := isClosed_eq hf.continuous (continuous_const.mul (hi.comp hF))
  choose u h₁ h₂ using h
  have hc : Continuous u := hf.continuous_iff.mpr (by
    simp only [Function.comp_def,h₂]
    exact continuous_const.mul hi)
  have hu : Function.Injective u := Function.LeftInverse.injective (show Function.LeftInverse F u from h₁)
  have op : IsOpen T := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    have p := Section.image_chart e.exp (f := u ∘ e.exp)
      (univ_mem (f := 𝓝 (e.exp.symm (F x)))) (hc.comp e.exp.continuous).continuousOn
      (hu.comp e.exp.injective).injOn
    have eq : u (F x) = x := hf.injective ((h₂ _).trans (Eq.symm hx))
    rw [Function.comp_apply,e.exp.apply_symm_apply,eq] at p
    refine mem_of_superset p ?_
    rintro _ ⟨z,_,rfl⟩
    change f (u (e.exp z)) = n * ι (F (u (e.exp z)))
    rw [h₂,h₁]
  have : ConnectedSpace G := e.exp.surjective.connectedSpace e.exp.continuous
  have top := (show IsClopen T from ⟨c,op⟩).eq_univ
    ⟨u 1,show f (u 1) = n * ι (F (u 1)) by rw [h₂,h₁]⟩
  exact fun x => show x ∈ T by rw [top]; exact mem_univ _

theorem endleaf (hf : LocallyLipschitz f) (emb : IsEmbedding f)
    (hi : Continuous ι) (li : LocallyLipschitz (ι ∘ F))
    (n : Contributes μ e D F s) (w : Law H μ F s) (g : ProperGrowth F)
    (t : ∀ᵐ x ∂μ, x ∈ s →
      diff e i (Q.horizontal.p ∘ f) x = diff e i (Q.horizontal.p ∘ (ι ∘ F)) x) :
    ∃ n : N, ∀ x, f x = n * ι (F x) := by
  obtain ⟨b,h⟩ := n.fibre w g (label_local (Q := Q) hf li)
    (label_derivative (H := H) hf li t)
  refine ⟨d.exp b,entire e emb w.lip.continuous hi (fun y => ?_)⟩
  obtain ⟨x,hx,rfl⟩ := h y
  refine ⟨x,hx,?_⟩
  rw [d.exp.apply_symm_apply,Function.comp_apply,hx,inv_mul_cancel_right]

end QINilpotent.PaperII.Short
