module

public import QINilpotent.PaperII.Quarter.Conjugate

/-! Restrict a conjugate to the highest plane. A skew
operator there is a multiple of the quarter turn. Squaring on a
single nonzero vector shows that the multiple is a sign. -/
@[expose] public section
namespace QINilpotent.PaperII.Quarter
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial Flow
open QINilpotent.PaperII.Planes Variation MatrixGroup Orbit RowCriterion Retract Adapted Roots
open QINilpotent.PaperII.Span Parabolic Reduction
open scoped RealInnerProductSpace InnerProduct
open EntirePlane

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J K : V →L[ℝ] V}

theorem sign {Q : E →L[ℝ] E} (q : Turn Q) (j : ComplexStructure G K)
    (b : K ∈ preserving E) (v : E) (n : v ≠ 0) :
    K v.val = (Q v).val ∨ K v.val = -(Q v).val := by
  let R := compress E E K
  have skew : R† = -R := by unfold R; rw [compress_adj,j.skew,map_neg]
  obtain ⟨r,h⟩ := q.axis R skew
  have t : R (R v) = -v := by
    apply Subtype.ext
    unfold R
    rw [compress_value b,compress_value b,j.square]
    rfl
  have z : r^2 = 1 := by
    rw [h] at t
    change r • Q (r • Q v) = -v at t
    rw [map_smul,smul_smul,q.square] at t
    apply smul_left_injective ℝ (neg_ne_zero.mpr n)
    simpa only [one_smul,pow_two] using t
  rw [← compress_value b v,show compress E E K = _ from h]
  rcases sq_eq_one_iff.mp z with rfl|rfl <;> simp

theorem dichotomy (p : Generated G D μ) {Q : hSpace T μ →L[ℝ] hSpace T μ}
    (q : Turn Q) (j : ComplexStructure G J) (h : a ∈ G) (v : hSpace T μ) (n : v ≠ 0) :
    a (Q v).val = J (a v.val) ∨ a (Q v).val = -J (a v.val) := by
  have c := j.conjugate p.polar h
  have w := sign q c (c.preserves p.closed p.torus μ) v n
  change a.symm (J (a v.val)) = _ ∨ a.symm (J (a v.val)) = _ at w
  rcases w with t|t
  · exact .inl (by rw [← t,a.apply_symm_apply])
  right
  have e := congrArg a t
  rw [a.apply_symm_apply,map_neg] at e
  rw [e,neg_neg]

end QINilpotent.PaperII.Quarter
