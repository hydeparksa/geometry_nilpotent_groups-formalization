module

public import QINilpotent.PaperII.Forms.Exterior

/-! The splitting of the exterior differential into its alternating
horizontal and vertical derivatives and the bracket terms. In particular
the invariant complex is a subcomplex of the de Rham complex. -/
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
    [FiniteDimensional ℝ L]

omit [FiniteDimensional ℝ L] in
theorem alt_zero (L : Type*) [NormedAddCommGroup L] [NormedSpace ℝ L] (n : ℕ) :
    alt (0 : L →L[ℝ] Form L n) = 0 :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ L ℝ).map_zero

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem gradient_const (e : ExpChart G L) (α : Form L n) (x : G) :
    gradient e (fun _ => α) x = 0 := by
  simp [gradient]

include H in
theorem ce_apply (α : Form L (n+1)) (v : Fin (n+2) → L) :
    ce e α v = -terms e α v := by
  have eq := frame_formula H (u := fun _ => α) contDiff_const 0 v
  simpa only [e.zero,gradient_const,alt_zero,FunLike.coe_zero,
    Pi.zero_apply,zero_sub] using! eq

include H in
theorem ce_scalar (α : Form L 0) : ce e α = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  have eq := frame_zero H (u := fun _ => α) contDiff_const 0 v
  simpa only [e.zero,gradient_const,alt_zero] using! eq

include H in
theorem split {u : G → Form L n} (hu : smooth e u) (x : G) :
    exterior e u x = alt (gradient e u x) + ce e (u x) := by
  obtain ⟨z,rfl⟩ := e.exp.surjective x
  cases n with
  | zero =>
    rw [ce_scalar H,add_zero]
    exact ContinuousAlternatingMap.ext (frame_zero H hu z)
  | succ n =>
    apply ContinuousAlternatingMap.ext
    intro v
    rw [add_apply,ce_apply H,frame_formula H hu,sub_eq_add_neg]

include H in
theorem invariant (α : Form L n) : exterior e (fun _ => α) = fun _ => ce e α := by
  funext x
  rw [split H (u := fun _ => α) contDiff_const,gradient_const,alt_zero,zero_add]

omit [FiniteDimensional ℝ L] in
include H in
theorem chart_exterior (u : G → Form L n) :
    chart e (exterior e u) = extDeriv (chart e u) := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [chart,exterior,ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_def,e.exp.symm_apply_apply,ExpChart.psi_dexp H.smooth]

include H in
theorem square_zero {u : G → Form L n} (hu : smooth e u) : exterior e (exterior e u) = 0 := by
  funext x
  rw [exterior,chart_exterior H,extDeriv_extDeriv_apply (smooth_chart H hu).contDiffAt (by simp)]
  rfl

include H in
theorem ce_closed (α : Form L n) : Closed e (ce e α) := by
  have eq := square_zero H (u := fun _ => α) contDiff_const
  rw [invariant H] at eq
  exact congrFun eq 1

end QINilpotent.PaperII.Forms
