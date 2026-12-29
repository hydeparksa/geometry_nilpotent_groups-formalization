module

public import QINilpotent.PaperII.ShortTranslation.Theorem
public import QINilpotent.PaperII.RowLeaves.Fubini

/-! Restriction to a single leaf. We may choose the basepoint where the ambient blocks restrict almost everywhere and the image has a horizontal increment outside the face. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Variation MatrixGroup Orbit Retract Adapted Roots
open QINilpotent.PaperII.Span Strings Diagram Parabolic
open Stratified Admissible Flow
variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
open MeasureTheory Measure
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] {B : G ≃ G}
    {K J : ℝ≥0} {g : G} {a : V ≃ₗ[ℝ] V} {U : G ≃* G} {z : H.horizontal.H E}

structure BadSlice (H : Stratified e D i c) (E : Submodule ℝ V) (B : G ≃ G) (g : G) : Prop where
  moved : ∃ z : H.horizontal.H E, H.horizontal.p (B (g * z.val)) - H.horizontal.p (B g) ∉ E
  blocks : ∀ᵐ z ∂(haar : Measure (H.horizontal.H E)),
    ∃ a : V ≃ₗ[ℝ] V, a ∈ fullGroup H.horizontal ∧
      blockAt H.horizontal B (g * z.val) a.toLinearMap

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
    [IsIsometricSMul G G] in
theorem slice_preserves {P : V →ₗ[ℝ] V}
    (b : blockAt H.horizontal B g P)
    (h : ∀ z : H.horizontal.H E, H.horizontal.p (B (g*z.val)) - H.horizontal.p (B g) ∈ E) :
    E.map P ≤ E := by
  rintro _ ⟨v,m,rfl⟩
  obtain ⟨A,lim,_,lift⟩ := b
  have w := (H.horizontal.cont.tendsto _).comp (lim (H.horizontal.lift v))
  rw [lift,show H.horizontal.p (H.horizontal.lift (P v)) = P v from H.horizontal.proj _] at w
  apply E.isClosed_of_finiteDimensional.mem_of_tendsto w
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [Function.comp_apply,projected_rescale _ _ _ hr]
  exact E.smul_mem _ (h ⟨_,H.horizontal.scale_H E r hr _ (H.horizontal.mem_H E m)⟩)

theorem Witness.slice (b : Witness H vol B) (lo : E ≠ ⊥) (hi : E ≠ ⊤) :
    ∃ g, BadSlice H E B g := by
  obtain ⟨K,f,u⟩ := b.bilip
  have w : ∀ᵐ x ∂vol, ∃ a : V ≃ₗ[ℝ] V, a ∈ fullGroup H.horizontal ∧
      blockAt H.horizontal B x a.toLinearMap := by
    filter_upwards [H.ae_block vol f] with x hx
    obtain ⟨a,p⟩ := hx
    let r := LinearEquiv.ofBijective a (H.block_equiv f u p).1
    exact ⟨r,blockAt.mem_fullGroup (a := r) p f u,p⟩
  by_contra fail
  apply (b.irreducible E ?_).elim lo hi
  filter_upwards [RowLeaves.slice H E w] with g hg a p
  apply Submodule.eq_of_le_of_finrank_le
  · apply slice_preserves p
    intro z
    by_contra k
    exact fail ⟨g,⟨z,k⟩,hg⟩
  exact ((LinearEquiv.ofBijective a (H.block_equiv f u p).1).finrank_map_eq E).ge

def rotated (H : Stratified e D i c) (E : Submodule ℝ V) (B : G ≃ G) (g : G) (U : G ≃* G)
    (z : H.horizontal.H E) := U (g⁻¹ * B (g * z.val))

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [FiniteDimensional ℝ V] in
theorem rotated_lip (E : Submodule ℝ V) (g : G) (hf : LipschitzWith K B)
    (hi : LipschitzWith J B.symm) (u : extendsBlock H.horizontal a U) :
    (∃ k, LipschitzWith k (rotated H E B g U)) ∧ IsEmbedding (rotated H E B g U) := by
  obtain ⟨l,r⟩ := RowCriterion.lip H H (π := U.toMonoidHom) (A := a.toLinearMap)
    ⟨u.1.cont,u.2⟩
  obtain ⟨f,t⟩ := RowLeaves.bounds (H := H) E g hf hi
  refine ⟨⟨_,r.comp ((isometry_mul_left g⁻¹).lipschitzWith.comp f)⟩,?_⟩
  have eU : IsEmbedding U :=
    (show G ≃ₜ G from ⟨U.toEquiv,u.1.cont,u.1.inv⟩).isEmbedding
  exact eU.comp ((isometry_mul_left g⁻¹).isEmbedding.comp (t.isEmbedding f.continuous))

end QINilpotent.PaperII.Short
