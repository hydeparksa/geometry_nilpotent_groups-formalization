module

public import QINilpotent.PaperII.ShortProjection.Close

/-! A non-constant transverse label survives the rotation. The projection is proper and has non-zero signed degree. -/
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
    {π : G →* H.horizontal.H E}

omit [IsIsometricSMul G G] [SecondCountableTopology G] in
theorem BadSlice.not_parallel (b : BadSlice H E B g) (π : G →* H.horizontal.H E)
    (u : extendsBlock H.horizontal a U) (p : push (operator a) E = E) :
    ¬ ∃ n : G, ∀ z, rotated H E B g U z = n * (π (rotated H E B g U z)).val := by
  rintro ⟨n,h⟩
  let f := rotated H E B g U
  have gU : Graded e i e i U.toMonoidHom a.toLinearMap := ⟨u.1.cont,u.2⟩
  have eq (z : H.horizontal.H E) :
      a (-H.horizontal.p g + H.horizontal.p (B (g * z.val))) =
        H.horizontal.p n + ((H.leaf E).horizontal.p (π (f z))).val := by
    have q := congrArg H.horizontal.p (show f z = n * (π (f z)).val from h z)
    have l : H.horizontal.p (f z) = a (H.horizontal.p (g⁻¹ * B (g * z.val))) :=
      gU.horizontal H H _
    rw [l,H.horizontal.add,H.horizontal.inv,H.horizontal.add] at q
    rw [H.leaf_projection]
    exact q
  obtain ⟨z,m⟩ := b.moved
  have q := eq 1
  rw [Subgroup.coe_one,mul_one] at q
  have aE : a (H.horizontal.p (B (g * z.val)) - H.horizontal.p (B g)) ∈ E := by
    rw [← add_sub_add_left_eq_sub _ _ (-(H.horizontal.p g)),map_sub,eq z,q,add_sub_add_left_eq_sub]
    exact E.sub_mem (Subtype.property _) (Subtype.property _)
  obtain ⟨x,hx,t⟩ := p.ge aE
  exact m ((a.injective t) ▸ hx)

theorem Retracts.degree (r : Retracts H E π) (g : G) (b : TwoBound H B)
    (u : extendsBlock H.horizontal a U) (p : push (operator a) E = E)
    (hf : LipschitzWith K (rotated H E B g U)) :
    let F := π ∘ rotated H E B g U
    (∃ k, LipschitzWith k F) ∧ ProperGrowth F ∧
      ∃ s : ℝ, s ≠ 0 ∧ Degree.hasDegree haar (H.leafChart E) (H.leaf_invariant E).restrict F s := by
  obtain ⟨_,q⟩ := RowCriterion.lip (H.leaf E) H r
  obtain ⟨_,l⟩ := RowCriterion.lip H H (π := U.toMonoidHom) (A := a.toLinearMap)
    ⟨u.1.cont,u.2⟩
  let A := π.comp (U.toMonoidHom.comp (H.horizontal.H E).subtype)
  have incl : LipschitzWith 1 (H.horizontal.H E).subtype :=
    (show Isometry (H.horizontal.H E).subtype from fun _ _ => rfl).lipschitzWith
  obtain ⟨C,c⟩ := r.close g b u
  exact ⟨⟨_,q.comp hf⟩,Short.degree (H.leaf E) haar (q.comp hf)
    (A := A) (q.comp (l.comp incl)) (r.bijective u p) c⟩

end QINilpotent.PaperII.Short
