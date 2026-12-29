module

public import QINilpotent.PaperI.EstimateRapid.Change
public import QINilpotent.PaperII.Integration.Product
public import QINilpotent.PaperII.Volume.Dimension

/-! The integral grading used in the heat argument may differ from the unit
letter grading. Its dilations extend polynomially to the zero parameter. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}

/-- A positive integral weight decomposition, together with the dilation law
in logarithmic coordinates. -/
structure GradedScale (e : ExpChart G L) where
  act : ℝ → L →L[ℝ] L
  basis : Basis (Fin (finrank ℝ L)) ℝ L
  weight : Fin (finrank ℝ L) → ℕ
  positive : ∀ j, 0 < weight j
  eigen : ∀ r j, act r (basis j) = r ^ weight j • basis j
  product : ∀ r x y, act r (e.product (x,y)) = e.product (act r x,act r y)

namespace GradedScale
variable (A : GradedScale e)

noncomputable def dim := ∑ j, A.weight j

theorem det (r : ℝ) : (A.act r).det = r ^ A.dim := by
  let f := (A.act r).toLinearMap
  have eq : LinearMap.toMatrix A.basis A.basis f = Matrix.diagonal
      (fun j => r ^ A.weight j) := by
    ext j k
    rw [LinearMap.toMatrix_apply,show f (A.basis k) = _ from A.eigen r k,
      map_smul,Basis.repr_self,Matrix.diagonal_apply,smul_apply]
    by_cases h : j = k <;> simp [h]
  change f.det = _
  rw [← LinearMap.det_toMatrix A.basis,eq,Matrix.det_diagonal,Finset.prod_pow_eq_pow_sum,dim]

theorem one (x : L) : A.act 1 x = x := by
  have h : (A.act 1).toLinearMap = LinearMap.id := by
    apply A.basis.ext
    intro j
    change A.act 1 (A.basis j) = A.basis j
    rw [A.eigen,one_pow,one_smul]
  exact LinearMap.congr_fun h x

theorem zero (x : L) : A.act 0 x = 0 := by
  have h : (A.act 0).toLinearMap = 0 := by
    apply A.basis.ext
    intro j
    change A.act 0 (A.basis j) = 0
    rw [A.eigen,zero_pow (A.positive j).ne',zero_smul]
  exact LinearMap.congr_fun h x

theorem mul (r s : ℝ) (x : L) : A.act (r*s) x = A.act r (A.act s x) := by
  have h : (A.act (r*s)).toLinearMap = (A.act r).toLinearMap.comp (A.act s).toLinearMap := by
    apply A.basis.ext
    intro j
    change A.act (r*s) (A.basis j) = A.act r (A.act s (A.basis j))
    rw [A.eigen,A.eigen,map_smul,A.eigen,smul_smul,mul_pow,mul_comm]
  exact LinearMap.congr_fun h x

theorem cancel {r : ℝ} (hr : r ≠ 0) (x : L) : A.act r⁻¹ (A.act r x) = x := by
  rw [← A.mul, inv_mul_cancel₀ hr,A.one]

theorem inverse {r : ℝ} (hr : r ≠ 0) (x : L) : A.act r (A.act r⁻¹ x) = x := by
  rw [← A.mul,mul_inv_cancel₀ hr,A.one]

noncomputable def equiv {r : ℝ} (hr : r ≠ 0) : L ≃L[ℝ] L where
  toLinearMap := (A.act r).toLinearMap
  invFun := A.act r⁻¹
  left_inv := A.cancel hr
  right_inv := A.inverse hr
  continuous_toFun := (A.act r).continuous
  continuous_invFun := (A.act r⁻¹).continuous

theorem expansion (r : ℝ) (x : L) :
    A.act r x = ∑ j, A.basis.coord j x • r ^ A.weight j • A.basis j := by
  conv_lhs => rw [← A.basis.sum_repr x]
  simp only [_root_.map_sum,map_smul,A.eigen,Basis.coord_apply]

theorem polynomial [FiniteDimensional ℝ L] : PolynomialMap (fun p : ℝ × L => A.act p.1 p.2) := by
  simp_rw [A.expansion]
  exact .sum _ fun j _ => .factor ((A.basis.coord j).comp (LinearMap.snd ℝ ℝ L))
    (((PolynomialMap.linear (LinearMap.fst ℝ ℝ L)).pow _).smul (.const _))

end GradedScale

end QINilpotent.PaperI.Estimates
