module

public import QINilpotent.PaperII.FirstRow.Outside

/-! Internal lowerings generate the whole face from any nonzero
point on its highest line. Apply this to the span of good vectors. -/
@[expose] public section
namespace QINilpotent.PaperII.FirstRow
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open Loss FaceOrbit

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}
variable {z : ((T →ₗ[ℝ] ℝ) ⧸ Submodule.span ℝ J)}

theorem span (g : Generated G D μ) (j : J ⊆ nodes G D) (o : Outside G D J H)
    (l : finrank ℝ (hSpace T μ) = 1) (m : x ∈ hSpace T μ) (n : x ≠ 0)
    (h : Good (Loss.quotient g o) z x) :
    (Loss.quotient g o).row 0 ≤ goodSpace (Loss.quotient g o) z := by
  let d := Loss.quotient g o
  have v : x ∈ d.row 0 := (quotient_row g o).symm ▸ (start_le μ J m)
  have w : hSpace T μ = ℝ ∙ x := Span.line_eq m n l
  rw [quotient_row]
  apply g.minimal j
  · rw [w]
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨v,h⟩)
  intro α a X p
  have e : d.label α = 0 := Submodule.Quotient.mk_eq_zero _ |>.mpr (Submodule.subset_span a)
  exact (internal p (by rw [map_neg,e,neg_zero] : d.label (-α) = 0)).good z

end QINilpotent.PaperII.FirstRow
