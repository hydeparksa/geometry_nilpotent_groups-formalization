module

public import QINilpotent.PaperII.ShortProjection.Source
public import QINilpotent.PaperII.ShortProjection.Adjust

/-! The differential restricted to the leaf and then rotated is the corresponding product of horizontal blocks. Choose the rotation on all principal-orbit points at once. -/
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
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (d : Loss.System (fullGroup H.horizontal) T Z)

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] in
theorem rotated_diff (hf : LipschitzWith K B) (h : extendsBlock H.horizontal a U)
    {b : V ≃ₗ[ℝ] V} (t : blockAt H.horizontal B (g * z.val) b.toLinearMap) :
    diff (H.leafChart E) (leafIncl e i E) (H.horizontal.p ∘ rotated H E B g U) z =
      (a * b).toLinearMap.comp E.subtype := by
  have p : pansuAt D B (g * z.val) := by
    obtain ⟨A,u,_⟩ := t
    exact ⟨A,u,u.continuous hf.locallyLipschitz⟩
  have u : Graded e i e i U.toMonoidHom a.toLinearMap := ⟨h.1.cont,h.2⟩
  apply diff_at
  intro v
  have q := H.block_deriv p v.val
  have eq : H.pansuBlock B (g * z.val) = b.toLinearMap := (Relation.compatible hf.locallyLipschitz t).1
  rw [eq] at q
  have r := (operator a).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (q.const_add (H.horizontal.p g⁻¹))
  change HasDerivAt (fun s : ℝ => H.horizontal.p (U.toMonoidHom
    (g⁻¹ * B (g * (z.val * e.exp (s • i v.val)))))) _ 0
  simp only [u.horizontal H H,H.horizontal.add,← mul_assoc]
  exact r

theorem BadSlice.choose_rotation (hf : LipschitzWith K B) (t : BadSlice H (d.row 0) B g) :
    ∃ (a : V ≃ₗ[ℝ] V) (U : G ≃* G), extendsBlock H.horizontal a U ∧
      push (operator a) (d.row 0) = d.row 0 ∧
      ∀ᵐ z ∂(haar : Measure (H.horizontal.H (d.row 0))),
        ∃ b : V ≃ₗ[ℝ] V, b ∈ fullGroup H.horizontal ∧
          diff (H.leafChart (d.row 0)) (leafIncl e i (d.row 0))
            (H.horizontal.p ∘ rotated H (d.row 0) B g U) z =
            b.toLinearMap.comp (d.row 0).subtype ∧
          (push (operator b) (d.row 0) ∈ orbit (fullGroup H.horizontal) (d.row 0) →
            Transverse (d.row 0) (push (operator b) (d.row 0))) := by
  let R := d.row 0
  let : MeasurableSpace (R →L[ℝ] V) := borel (R →L[ℝ] V)
  have : BorelSpace (R →L[ℝ] V) := ⟨rfl⟩
  let u := H.horizontal.p ∘ RowLeaves.translated (H := H) R B g
  have c : Continuous u := H.horizontal.cont.comp
    (hf.continuous.comp (continuous_const.mul continuous_subtypeVal))
  have m := (Generic.block_measurable (H.leafChart R) (leafIncl e i R) c).measurable
  obtain ⟨a,p,f,w⟩ := adjust (μ := (haar : Measure (H.horizontal.H R))) d m
  have mem := mem_operators.mp (principal_sub _ p)
  obtain ⟨U,h⟩ := mem
  refine ⟨a,U,h,f,?_⟩
  filter_upwards [t.blocks,w] with z hz ht
  obtain ⟨b,hb,q⟩ := hz
  refine ⟨a*b,(fullGroup H.horizontal).mul_mem ⟨U,h⟩ hb,rotated_diff hf h q,?_⟩
  have eq : push (operator (a*b)) R = push (operator a)
      (Planes.plane (H.leaf R) H (RowLeaves.translated (H := H) R B g) z) := by
    rw [RowLeaves.image_plane hf q]
    exact push_mul (operator a) (operator b) R
  rw [eq]
  exact ht

end QINilpotent.PaperII.Short
