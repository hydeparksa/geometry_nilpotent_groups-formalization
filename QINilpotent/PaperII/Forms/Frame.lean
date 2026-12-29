module

public import QINilpotent.PaperII.Forms.Basic
public import QINilpotent.PaperII.Weak.Jacobian
public import QINilpotent.PaperII.Weak.Bracket
public import QINilpotent.PaperII.Carnot.Triangular

/-! Left invariant fields in the exponential chart form a frame. Its
brackets are the fields of the Lie brackets, with the sign convention
used for the Chevalley–Eilenberg differential. -/
@[expose] public section
namespace QINilpotent.PaperII.Forms
open Module Filter Topology Weak
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    {n : ℕ}

noncomputable def left (e : ExpChart G L) (v x : L) := e.psi x v

include H in
theorem smooth_left (v : L) : ContDiff ℝ ∞ (left e v) :=
  (ExpChart.smooth_psi H.smooth).clm_apply contDiff_const

include H in
theorem der_left {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : G → Y}
    (hf : smooth e f) (x v : L) :
    fderiv ℝ (f ∘ e.exp) x (left e v x) = field e v f (e.exp x) := by
  let a := fun z => e.product (x,z)
  have hc : ContDiff ℝ ∞ (f ∘ e.exp) := hf
  have eq := ((hc.differentiable (by simp) (a 0)).hasFDerivAt.comp 0
    (show HasFDerivAt a (e.psi x) 0 from ExpChart.left_at_zero H.smooth x)).fderiv
  have h : (f ∘ e.exp) ∘ a = fun z => f (e.exp x * e.exp z) := by
    funext z
    simp only [a,ExpChart.product,Function.comp_apply,e.exp.apply_symm_apply]
  rw [h,show a 0 = x by simp [a,ExpChart.product,e.zero]] at eq
  exact DFunLike.congr_fun eq.symm v

omit [IsTopologicalGroup G] in
theorem log_field (e : ExpChart G L) (x v : L) :
    field e v e.exp.symm (e.exp x) = left e v x := rfl

variable [FiniteDimensional ℝ L]

include H in
theorem bracket_frame (v w x : L) :
    VectorField.lieBracket ℝ (left e v) (left e w) x = left e (e.ad v w) x := by
  have hl : smooth e e.exp.symm := by
    unfold smooth
    rw [Homeomorph.symm_comp_self]
    exact contDiff_id
  have eq (a : L) : field e a e.exp.symm ∘ e.exp = left e a := rfl
  have hd (a b : L) := der_left H (hl.field H.smooth a) x b
  simp only [eq] at hd
  have br : bracket H.triangular v w = e.ad v w :=
    (ExpChart.ad_deriv_apply H.smooth v w).deriv
  rw [VectorField.lieBracket,hd,hd,field_commutator H.triangular H.smooth hl,br,log_field]

end QINilpotent.PaperII.Forms
