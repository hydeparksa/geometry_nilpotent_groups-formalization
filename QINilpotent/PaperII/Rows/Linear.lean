module

public import QINilpotent.PaperII.Rows.Bounds

/-! The field obtained by inserting one scalar test depends
linearly on its differential. This holds pointwise, without any rank
condition on the remaining rows. -/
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
variable {ι : Type*} [Fintype ι] {c : ι → E → ℝ} {q : ι → E → ℝ} {p : E → ℝ}

open Function

noncomputable def rowDet (A : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) :
    Box d →ₗ[ℝ] ℝ where
  toFun w := (A.updateRow j w).det
  map_add' := A.det_updateRow_add j
  map_smul' := A.det_updateRow_smul j

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem update_det (g : Fin d → E → ℝ) (p : E → ℝ) (j : Fin d) (w : Fin d → E) (x : E) :
    (rowMatrix (update g j p) w x).det =
      rowDet (rowMatrix g w x) j (fun i => fderiv ℝ p x (w i)) := by
  change _ = (Matrix.updateRow _ _ _).det
  congr 1
  ext i t
  by_cases h : i = j <;> simp [Matrix.updateRow_apply,rowMatrix,h]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem cof_linear (g : Fin d → E → ℝ) (j : Fin d) (v : Fin (d+1) → E)
    (coef : ι → ℝ) (q : ι → E → ℝ) (p : E → ℝ) (x : E)
    (h : ∀ w, fderiv ℝ p x w = ∑ n, coef n * fderiv ℝ (q n) x w) :
    cof (update g j p) v x = ∑ n, coef n • cof (update g j (q n)) v x := by
  have t (w : Fin d → E) : (fun i => fderiv ℝ p x (w i)) =
      ∑ n, coef n • (fun i => fderiv ℝ (q n) x (w i)) := by
    funext i
    simp [Finset.sum_apply,h]
  simp only [cof,update_det,t,map_sum,map_smul,Finset.mul_sum,Finset.sum_smul,Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun i _ =>
    by simp [smul_smul,mul_left_comm]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem LipRows.update (hg : LipRows g) (j : Fin d) (hp : LipschitzWith k p) :
    LipRows (Function.update g j p) := by
  intro i
  by_cases h : i = j
  · rw [h,Function.update_self]
    exact ⟨_,hp⟩
  rw [Function.update_of_ne h]
  exact hg i

theorem replace_row (hg : LipRows g) (ha : Bounded a) (hp : LipschitzWith k p)
    (hq : ∀ i, ∃ l, LipschitzWith l (q i)) (hc : ∀ i, LocallyLipschitz (c i))
    (h : ∀ᵐ x ∂μ, ∀ w, fderiv ℝ p x w = ∑ n, c n x * fderiv ℝ (q n) x w)
    (law : ∀ i, Equation μ a (update g j (q i))) : Equation μ a (update g j p) := by
  intro v
  have t (i) := hg.update j (hq i).choose_spec
  have r := hg.update j hp
  exact combine hc (fun i => (t i).field v) (r.field v) ha
    (h.mono fun x hx => cof_linear g j v (fun n => c n x) q p x hx)
    (fun i => (t i).free v) (r.free v) (fun i => law i v)

end QINilpotent.PaperII.Leaf
