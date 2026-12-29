module

public import QINilpotent.PaperII.Rows.Limit
public import QINilpotent.PaperII.Forms.VolumeForm

/-! The divergence equation for a product of scalar differentials.
Using the determinant in rows makes the dependence on any one
differential linear. -/
@[expose] public section
namespace QINilpotent.PaperII.Leaf
open Module Filter Topology Set Metric MeasureTheory NNReal
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ] {s : Set E}
    {a b χ : E → ℝ} {Y Z : E → E} {k l : ℝ≥0} {x : E}
    {d : ℕ} {v : Fin (d+1) → E} {w : Fin d → E} {j : Fin d}
    {g : Fin d → E → ℝ} {ξ : E →L[ℝ] ℝ}
open Forms

def LipRows (g : Fin d → E → ℝ) := ∀ j, ∃ k, LipschitzWith k (g j)

noncomputable def rows (g : Fin d → E → ℝ) (x : E) : E →L[ℝ] Box d :=
  ContinuousLinearMap.pi fun i => fderiv ℝ (g i) x

noncomputable def rowMatrix (g : Fin d → E → ℝ) (w : Fin d → E) (x : E) :
    Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i t => fderiv ℝ (g i) x (w t)

noncomputable def top (d : ℕ) := volumeForm (Pi.basisFun ℝ (Fin d))

noncomputable def cof (g : Fin d → E → ℝ) (v : Fin (d+1) → E) (x : E) :=
  ∑ i, (sign i * (rowMatrix g (i.removeNth v) x).det) • v i

def Equation (μ : Measure E) (a : E → ℝ) (g : Fin d → E → ℝ) :=
  ∀ v, DivFree μ a (cof g v)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem det_rows (g : Fin d → E → ℝ) (w : Fin d → E) (x : E) :
    top d (rows g x ∘ w) = (rowMatrix g w x).det := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem cof_pairing (a : E → ℝ) (g : Fin d → E → ℝ) (x : E) (v : Fin (d+1) → E)
    (ξ : E →L[ℝ] ℝ) :
    a x * ξ (cof g v x) = wedge ξ (a x • (top d).compContinuousLinearMap (rows g x)) v := by
  rw [cof,map_sum,Finset.mul_sum,wedge_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,det_rows]
  simp only [sign,smul_eq_mul,zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
  ring

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsAddHaarMeasure μ] in
theorem equation_of_weak {U : E → Form E d}
    (h : weakClosed μ U)
    (e : ∀ᵐ x ∂μ, U x = a x • (top d).compContinuousLinearMap (rows g x)) :
    Equation μ a g := by
  intro v χ hc hs
  refine Eq.trans (integral_congr_ae ?_) (h χ hc hs v)
  filter_upwards [e] with x hx
  rw [hx,cof_pairing]

end QINilpotent.PaperII.Leaf
