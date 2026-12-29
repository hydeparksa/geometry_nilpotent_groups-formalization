module

public import QINilpotent.PaperII.AuditExamples.Group

/-! Differentiating conjugation computes the Lie bracket in the coordinates of the group. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit.Examples
open Module Set Filter Topology Metric NNReal
open scoped ContDiff

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (q : Plane →ₗ[ℝ] Z)

noncomputable def bracket (x y : L Z) : L Z :=
  (0,area x.1 y.1,q (y.2.1 • x.1 - x.2.1 • y.1))

theorem correction_sum (x y : Plane) (w u t : ℝ) :
    correction (t • x) (t*w) y u +
    correction (t • x + y) (t*w+u+area (t • x) y/2) (-(t • x)) (-(t*w)) =
    t • (u • x - w • y) + (t^2/2) • (area x y • x) := by
  ext <;> simp [correction,area] <;> ring

theorem Ad (t : ℝ) (x y : L Z) :
    (e q).Ad ((e q).exp (t • x)) y =
      y + t • bracket q x y + (t^2/2) • bracket q x (bracket q x y) := by
  apply (e q).exp.injective
  rw [ExpChart.exp_Ad,inverse,product,product]
  apply congrArg (e q).exp
  apply Prod.ext
  · simp [mul,bracket]
  apply Prod.ext
  · simp [mul,bracket,area]
    ring
  have d := congrArg q (correction_sum x.1 y.1 x.2.1 y.2.1 t)
  rw [map_add,map_add,map_smul q t,map_smul q (t^2/2)] at d
  simp only [mul,bracket,Prod.smul_fst,Prod.smul_snd,Prod.fst_neg,Prod.snd_neg,smul_eq_mul,
    Prod.snd_add,smul_zero,sub_zero]
  rw [add_assoc _ (q _),add_comm _ (-(t • x.2.2)),← add_assoc,add_assoc _ (q _),d]
  abel

theorem ad (x y : L Z) : (e q).ad x y = bracket q x y := by
  have a : ContDiff ℝ ∞ (e q).product := smooth q
  have der := ExpChart.ad_deriv_apply a x y
  simp only [Ad] at der
  have hs : HasDerivAt (fun t : ℝ => t^2/2) 0 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).pow 2).div_const 2
  have h := (((hasDerivAt_id' (0:ℝ)).smul_const (bracket q x y)).const_add y).add
    (hs.smul_const (bracket q x (bracket q x y)))
  exact der.unique (by simpa using! h)

end QINilpotent.PaperII.Audit.Examples
