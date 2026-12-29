module

public import QINilpotent.PaperII.Assignment.Propagation

/-! Flow invariance of an event and the first block on the event suffice for
a pointwise coset inclusion on the entire essential support. -/
@[expose] public section
namespace QINilpotent.PaperII.Assignment
open Module Filter Topology Set Metric MeasureTheory Measure NNReal
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {P : Horizontal e D V} {E R : Submodule ℝ V}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    {S : G → Prop} {B : G ≃ G} {K J : ℝ≥0}

def invariantAlong (P : Horizontal e D V) (μ : Measure G) (E : Submodule ℝ V)
    (S : G → Prop) : Prop :=
  ∀ v ∈ E, ∀ᵐ x ∂μ, ∀ᵐ t : ℝ, S x → S (x * P.lift (t • v))

theorem support_leaf (T : Triangular e) (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm)
    (inv : invariantAlong P μ E S)
    (ha : ∀ᵐ x ∂μ, S x → ∃ b, blockAt P B x b ∧ E.map b = E)
    (x : G) (hx : x ∈ essential μ S) (g : G) (hg : g ∈ P.H E) :
    x * g ∈ essential μ S ∧ (B x)⁻¹ * B (x * g) ∈ P.H E := by
  let L' := P.lines E
  refine propagate L' essential_closed hf.continuous ?_ x hx g hg
  intro v t y hy
  have cl : IsClosed (P.H E : Set G) :=
    (Subgroup.closure L'.generators).isClosed_topologicalClosure
  have c : Continuous (fun z : G => z * L'.line v t) := continuous_id.mul continuous_const
  have closed : IsClosed {z | z * L'.line v t ∈ essential μ S ∧
        (B z)⁻¹ * B (z * L'.line v t) ∈ P.H E} :=
    (essential_closed.preimage c).inter
      (cl.preimage (hf.continuous.inv.mul (hf.continuous.comp c)))
  refine essential_subset closed ?_ hy
  have full := parallel_ae (L'.lip v).continuous.measurable (ha.and (ae_essential_mem μ S))
  filter_upwards [full,inv v.val v.property] with z hz h
  intro hs
  have regular : ∀ᵐ s : ℝ, z * L'.line v s ∈ essential μ S ∧
      firstOrder L' B (z * L'.line v s) := by
    filter_upwards [hz,h] with s h' hs'
    obtain ⟨b,hb,he⟩ := h'.1 (hs' hs)
    exact ⟨h'.2 (hs' hs),hb.firstOrder hf hi he⟩
  have hl := (isometry_mul_left z).lipschitzWith.comp (L'.lip v)
  constructor
  · exact closure_minimal (Subset.refl _) (essential_closed.preimage hl.continuous)
      ((dense_of_ae (regular.mono fun _ hw => hw.1)) t)
  · have step := curve_in_coset T (hf.comp hl) cl
      (regular.mono fun s hs' => hs'.2.tangent v z s) 0 t
    simpa only [Function.comp_apply,L'.zero,mul_one] using step

end QINilpotent.PaperII.Assignment
