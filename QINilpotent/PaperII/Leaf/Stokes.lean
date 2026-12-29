module

public import QINilpotent.PaperII.Leaf.Cube
public import QINilpotent.PaperII.Forms.Contraction

/-! Stokes on a parametrised box. The exterior power of the
scale common to all faces has been divided out on both sides. -/
@[expose] public section
namespace QINilpotent.PaperII.Leaf
open Module Filter Topology Set Metric MeasureTheory NNReal
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped ContDiff

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {d : ℕ} {r : ℝ} {x : E}
    {v : Fin (d+1) → E} {i : Fin (d+1)} {j : Fin (d+1) × Bool}
open Forms

noncomputable def flux (u : E → Form E d) (x : E) (r : ℝ) (v : Fin (d+1) → E) :=
  ∑ j : Side d, ∫ t, orientation j * u (x + r • offset v j t) (j.1.removeNth v) ∂cube d

theorem stokes {u : E → Form E d} (hu : ContDiff ℝ ∞ u) (x : E)
    (r : ℝ) (v : Fin (d+1) → E) :
    flux u x r v = ∫ t, r * extDeriv u (x + r • frame v t) v ∂cube (d+1) := by
  let L := r • frame v
  let X (t : Box (d+1)) := x + L t
  let w (i : Fin (d+1)) (y : E) := u y (i.removeNth v)
  let a (i : Fin (d+1)) (t : Box (d+1)) := sign i * w i (X t)
  have sw (i) : ContDiff ℝ ∞ (w i) := (simple (i.removeNth v)).contDiff.comp hu
  have sa (i) : ContDiff ℝ ∞ (a i) :=
    contDiff_const.mul ((sw i).comp (contDiff_const.add L.contDiff))
  have eq (t : Box (d+1)) :
      ∑ i, fderiv ℝ (a i) t (Pi.single i 1) = r * extDeriv u (X t) v := by
    rw [extDeriv_apply (hu.differentiable (by simp) _),Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have dX : HasFDerivAt X L t := L.hasFDerivAt.const_add x
    have dt := (((sw i).differentiable (by simp) (X t)).hasFDerivAt.comp t dX).const_mul (sign i)
    rw [show fderiv ℝ (a i) t = _ from dt.fderiv]
    change sign i * fderiv ℝ (w i) (X t) (r • frame v (Pi.single i 1)) = _
    simp only [frame_axis,
      map_smul,smul_eq_mul,sign,zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,w]
    ring
  have int : IntegrableOn (fun t => ∑ i, fderiv ℝ (a i) t (Pi.single i 1)) (Icc 0 1) := by
    refine ContinuousOn.integrableOn_compact isCompact_Icc (Continuous.continuousOn ?_)
    exact continuous_finsetSum _ fun i _ =>
      ((sa i).continuous_fderiv (by simp)).clm_apply continuous_const
  have z := integral_divergence_of_hasFDerivAt_off_countable' (0 : Box (d+1)) 1
    (fun _ => zero_le_one) a (fun i => fderiv ℝ (a i)) ∅ countable_empty
    (fun i => (sa i).continuous.continuousOn)
    (fun t _ i => ((sa i).differentiable (by simp) t).hasFDerivAt) int
  simp_rw [eq] at z
  refine Eq.trans ?_ z.symm
  rw [flux,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool,sub_eq_add_neg,← integral_neg]
  simp only [orientation,ite_true,Bool.false_eq_true,ite_false,neg_mul]
  rfl

end QINilpotent.PaperII.Leaf
