module

public import QINilpotent.PaperII.WeakMinor.Uniform

/-! Allow all the other rows to vary during a single
replacement. Only their common Lipschitz bound enters the estimate. -/
@[expose] public section
namespace QINilpotent.PaperII.WeakMinor
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ]
    {a b χ f g : E → ℝ} {Y : E → E} {k l : ℝ≥0} {x : E}
    {d : ℕ} {v : Fin (d+1) → E} {w : Fin d → E} {j : Fin (d+1)}
    {u : Fin (d+1) → E → ℝ} {r : Fin d → E → ℝ}
variable {F : ℕ → E → ℝ} {Y' : ℕ → E → E} {U : Filter ℕ}
variable {P : ℕ → Fin (d+1) → E → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem det_bound (a : ∀ i, LipschitzWith k (r i)) (w : Fin d → E) (x : E) :
    ‖(rowMatrix r w x).det‖ ≤ ‖top d‖ * ∏ i, (k:ℝ) * ‖w i‖ := by
  rw [← det_rows]
  refine ((top d).le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) ?_) (norm_nonneg _))
  intro i _
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg k.coe_nonneg (norm_nonneg _))).mpr fun j => ?_
  exact ((fderiv ℝ (r j) x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ (a j)) (norm_nonneg _))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem bounded (k : ℝ≥0) (v : Fin (d+1) → E) :
    ∃ C : ℝ, ∀ r : Fin d → E → ℝ, (∀ j, LipschitzWith k (r j)) → ∀ x, ‖cof r v x‖ ≤ C := by
  let M i := ‖top d‖ * ∏ j, (k:ℝ) * ‖(Fin.removeNth i v) j‖
  refine ⟨∑ i, ‖sign i‖ * M i * ‖v i‖,fun r h x => ?_⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul,norm_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (det_bound h _ _) (norm_nonneg _)) (norm_nonneg _)

theorem one_row (a : ∀ n i, LipschitzWith l (P n i))
    (h : ∀ n, LipschitzWith k (F n)) (b : LipschitzWith k f)
    (t : ∀ x, Tendsto (fun n => F n x) U (𝓝 (f x))) (c : ContDiff ℝ ∞ χ)
    (p : HasCompactSupport χ) (j : Fin (d+1)) (v : Fin (d+1) → E) :
    Tendsto (fun n => test μ χ (Function.update (P n) j (F n)) v -
      test μ χ (Function.update (P n) j f) v) U (𝓝 0) := by
  have m (n) : LipRows (P n) := fun i => ⟨_,a n i⟩
  have r (n) : LipRows (j.removeNth (P n)) := fun i => m n _
  obtain ⟨C,q⟩ := bounded l v
  have z := against_fields (μ := μ) h b t c p (fun n => (r n).field v)
    (fun n => q _ (fun i => a n _))
  have g := (z.const_mul (sign j)).neg
  simp only [mul_zero,neg_zero,mul_sub,neg_sub] at g
  simp_rw [fun n => update (μ := μ) (m n) j v (h n) c p,
    fun n => update (μ := μ) (m n) j v b c p,neg_sub_neg]
  exact g

theorem replace (m : ∀ n i, LipschitzWith k (P n i)) (b : ∀ i, LipschitzWith k (u i))
    (t : ∀ i x, Tendsto (fun n => P n i x) U (𝓝 (u i x))) (c : ContDiff ℝ ∞ χ)
    (p : HasCompactSupport χ) (v : Fin (d+1) → E) :
    Tendsto (fun n => test μ χ (P n) v) U (𝓝 (test μ χ u v)) := by
  let R (S : Finset (Fin (d+1))) (n : ℕ) (i : Fin (d+1)) := if i ∈ S then P n i else u i
  have law (S) : Tendsto (fun n => test μ χ (R S n) v) U (𝓝 (test μ χ u v)) := by
    induction S using Finset.induction_on with
    | empty => simpa [R] using (tendsto_const_nhds (x := test μ χ u v) (f := U))
    | @insert j S e ih =>
      have a (n i) : LipschitzWith k (R S n i) := by unfold R; split <;> first | apply m | apply b
      have z (n) : Function.update (R S n) j (P n j) = R (insert j S) n := by
        funext i
        by_cases h : i = j <;> simp [R,h]
      have w (n) : Function.update (R S n) j (u j) = R S n := by
        funext i
        by_cases h : i = j <;> simp [R,h,e]
      have g := (one_row (μ := μ) a (fun n => m n j) (b j) (t j) c p j v).add ih
      simpa only [z,w,sub_add_cancel,zero_add] using g
  simpa [R] using law Finset.univ

theorem limit {P : ℕ → Fin d → E → ℝ} (m : ∀ n i, LipschitzWith k (P n i))
    (b : ∀ i, LipschitzWith k (r i)) (t : ∀ i x, Tendsto (fun n => P n i x) U (𝓝 (r i x)))
    (c : ContDiff ℝ ∞ χ) (p : HasCompactSupport χ) (w : Fin d → E) :
    Tendsto (fun n => test μ χ (P n) w) U (𝓝 (test μ χ r w)) := by
  cases d with
  | zero =>
    have e (n) : P n = r := funext fun i => Fin.elim0 i
    simp_rw [e]
    exact tendsto_const_nhds
  | succ d => exact replace m b t c p w

end QINilpotent.PaperII.WeakMinor
