module

public import QINilpotent.PaperII.Quarter.Extension

/-! The positive Gram operator belongs to the identity
component. Thus every conjugate of our complex structure
is again skew for the original metric. -/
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

theorem gram (p : PolarGroup G) (h : a ∈ G) :
    operator a * (operator a)† ∈ principal G := by
  obtain ⟨X,_,u,c⟩ := p _ h
  have t : flow X 1 ∈ principal G := flow_connected c 1
  rw [u] at t
  have w := principal_conjugate h t
  rwa [← mul_assoc,mul_assoc _ (operator a) (operator a⁻¹),op_inv,mul_one] at w

theorem conjugate_skew (h : J† = -J) (b : B * A = 1)
    (w : Commute J (A * A†)) : (B * J * A)† = -(B * J * A) := by
  have t : A† * B† = 1 := by rw [← adj_mul,b]; simp
  rw [adj_mul,adj_mul,h,neg_mul,mul_neg]
  congr 1
  calc
    A† * (J * B†) = B * (A * A†) * J * B† := by rw [← mul_assoc B A,b,one_mul,mul_assoc]
    _ = B * J * A := by rw [mul_assoc B,← w.eq,← mul_assoc,← mul_assoc,mul_assoc _ _ (B†),t,mul_one]

theorem ComplexStructure.conjugate (j : ComplexStructure G J) (p : PolarGroup G)
    (h : a ∈ G) : ComplexStructure G (operator a⁻¹ * J * operator a) := by
  refine ⟨conjugate_skew j.skew (inv_op _) (j.central _ (gram p h)),?_,?_⟩
  · intro x
    change a.symm (J (a (a.symm (J (a x))))) = -x
    rw [a.apply_symm_apply,j.square,map_neg,a.symm_apply_apply]
  intro X u
  have t := (j.central _ (principal_conjugate h u)).eq
  have k := congrArg (fun M => operator a⁻¹ * M * operator a) t
  simp only [mul_assoc,inv_op,mul_one] at k
  show _ * X = X * _
  simpa only [mul_assoc,← mul_assoc (operator a⁻¹) (operator a),inv_op,one_mul] using k

theorem ComplexStructure.lie (j : ComplexStructure G J) (h : ClosedGroup G) (m : X ∈ alg G) :
    Commute J X := by
  have w : (fun t => J * flow X t) = fun t => flow X t * J :=
    funext fun t => (j.central _ (h.line_principal m t)).eq
  have u := (flow_deriv_zero X).const_mul J
  rw [w] at u
  exact u.unique ((flow_deriv_zero X).mul_const J)

theorem ComplexStructure.preserves (j : ComplexStructure G J) (h : ClosedGroup G)
    (t : Torus G T) (μ : T →ₗ[ℝ] ℝ) : J ∈ preserving (hSpace T μ) := by
  intro x m
  rw [mem_hSpace] at m ⊢
  intro H
  have w := DFunLike.congr_fun (j.lie h (t.le H.property)).eq x
  change J (H.val x) = H.val (J x) at w
  rw [← w,m,map_smul]

end QINilpotent.PaperII.Quarter
