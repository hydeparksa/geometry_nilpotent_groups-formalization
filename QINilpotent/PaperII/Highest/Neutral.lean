module

public import QINilpotent.PaperII.Highest.Scaled

/-! Compress the orbit of a nonzero highest vector back
to its weight space. The compression theorem expresses every
resulting vector in the span of the neutral rotations. -/
@[expose] public section
namespace QINilpotent.PaperII.HighestSpace
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial Flow
open QINilpotent.PaperII.Planes Variation MatrixGroup Orbit RowCriterion Retract Adapted Roots
open QINilpotent.PaperII.Span Parabolic Reduction
open scoped RealInnerProductSpace InnerProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}

open NormedSpace

theorem neutral (p : Generated G D μ) (b : Graph.Simple G ⊤)
    (v : hSpace T μ) (n : v ≠ 0) {W : Submodule ℝ (hSpace T μ)}
    (h : ∀ X ∈ skewCentraliser G T,
      compress (hSpace T μ) (hSpace T μ) (exp X) v ∈ W) : W = ⊤ := by
  let E := hSpace T μ
  have t (A : V →L[ℝ] V) (a : A ∈ principal G) : compress E E A v ∈ W := by
    have y : compress E E A ∈ middleSpan G T E :=
      red_compression p.torus p.closed p.polar p.regular p.highest a
    unfold middleSpan at y
    generalize compress E E A = M at *
    induction y using Submodule.span_induction with
    | mem _ m =>
      obtain ⟨X,x,rfl⟩ := m
      exact h X x
    | zero => exact W.zero_mem
    | add M N _ _ u w => exact W.add_mem u w
    | smul r M _ u => exact W.smul_mem r u
  have q : cyclic G (ℝ ∙ v.val) ≤ W.comap E.orthogonalProjectionOnto.toLinearMap := by
    apply cyclic_le
    intro A a x m
    obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp m
    change E.orthogonalProjectionOnto (A (s • v.val)) ∈ W
    rw [map_smul,map_smul]
    exact W.smul_mem _ (t A a)
  have f := b.generates v.val (Submodule.mem_top) (fun u => n (Subtype.ext u))
  refine top_unique fun w _ => ?_
  have z : E.orthogonalProjectionOnto w.val ∈ W := q (f (Submodule.mem_top (x := w.val)))
  rwa [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at z

end QINilpotent.PaperII.HighestSpace
