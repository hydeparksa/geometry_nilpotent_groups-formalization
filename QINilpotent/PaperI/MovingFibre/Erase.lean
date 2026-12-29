module

public import QINilpotent.PaperI.FreeDrift.Polynomial
public import QINilpotent.PaperI.PowerTravel.Compact
public import QINilpotent.PaperII.Differentiation.Vertical

/-! Rescaling a single free letter. At zero this is the retraction onto all remaining letters. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} (W : Free.Model V n) (b : Basis ι ℝ V) (j : ι)

noncomputable def axis (t : ℝ) : V →ₗ[ℝ] V :=
  LinearMap.id + (t-1) • (b.coord j).smulRight (b j)

theorem axis_self (t : ℝ) : axis b j t (b j) = t • b j := by
  rw [axis,LinearMap.add_apply,LinearMap.id_apply,LinearMap.smul_apply,
    LinearMap.smulRight_apply,Basis.coord_apply,Basis.repr_self,Finsupp.single_eq_same,
    one_smul,sub_smul,one_smul]
  abel

theorem axis_other {k : ι} (h : k ≠ j) (t : ℝ) : axis b j t (b k) = b k := by
  simp [axis,Basis.coord_apply,h.symm]

theorem axis_comp (t s : ℝ) : (axis b j t).comp (axis b j s) = axis b j (t*s) := by
  apply b.ext
  intro k
  rw [LinearMap.comp_apply]
  by_cases h : k = j
  · rw [h,axis_self,map_smul,axis_self,axis_self,smul_smul,mul_comm]
  · rw [axis_other b j h,axis_other b j h,axis_other b j h]

theorem axis_one : axis b j 1 = LinearMap.id := by simp [axis]

noncomputable def retract (t : ℝ) : W.G →* W.G := W.substitution.act (axis b j t)

theorem retract_cont (t : ℝ) : Continuous (retract W b j t) := W.substitution.cont _

theorem retract_axis (t : ℝ) :
    retract W b j 0 (W.e.exp (t • W.i (b j))) = 1 := by
  rw [← map_smul W.i]
  change W.substitution.act _ (W.H.horizontal.lift _) = _
  rw [W.substitution.lift,map_smul,axis_self,zero_smul,smul_zero]
  change W.e.exp (W.i 0) = 1
  rw [map_zero,W.e.zero]

theorem retract_retract (s t : ℝ) (x : W.G) :
    retract W b j s (retract W b j t x) = retract W b j (s*t) x := by
  rw [retract,retract,retract,← axis_comp,W.substitution.comp,MonoidHom.comp_apply]

noncomputable def chartAxis (t : ℝ) :=
  W.linear W.H.central le_rfl (W.i.comp (axis b j t))

theorem chartAxis_poly : PolynomialMap (chartAxis W b j) := by
  apply W.polynomial_linear
  intro x
  exact ((PolynomialMap.const x).add
    ((PolynomialMap.identity.sub (.const 1)).smul (.const ((b.coord j x) • b j)))).map W.i

theorem log_retract (t : ℝ) (y : W.G) :
    W.e.exp.symm (retract W b j t y) = chartAxis W b j t (W.e.exp.symm y) := by
  apply W.e.exp.injective
  rw [chartAxis,W.exp_linear,W.e.exp.apply_symm_apply,W.e.exp.apply_symm_apply]
  rfl

end QINilpotent.PaperI.Moving
