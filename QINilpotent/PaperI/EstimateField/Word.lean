module

public import QINilpotent.PaperI.EstimateField.Change
public import QINilpotent.PaperI.EstimateGrading.Rows

/-! Words of signed right derivatives. Their unit length controls moment
cancellation while their actual degree supplies a geometric gain. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff SchwartzMap

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c)
    {ι : Type*}

open OrthogonalAction

noncomputable def rightK (law : smoothLaw e) (X : ι → L) (w : List ι) : End ℝ (Kernel e) :=
  (w.map (fun j => diff law (X j))).prod

noncomputable def rightW (X : ι → L) (w : List ι) : 𝓢(L, ℝ) →L[ℝ] 𝓢(L, ℝ) :=
  (w.map (fun j => rightS C (X j))).prod

omit [FiniteDimensional ℝ L] in
theorem rightK_cons (law : smoothLaw e) (X : ι → L) (j : ι) (w : List ι) :
    rightK law X (j::w) = diff law (X j) * rightK law X w := by simp [rightK]

omit [FiniteDimensional ℝ L] in
theorem rightK_snoc (law : smoothLaw e) (X : ι → L) (w : List ι) (j : ι) :
    rightK law X (w++[j]) = rightK law X w * diff law (X j) := by simp [rightK]

theorem rightW_cons (X : ι → L) (j : ι) (w : List ι) :
    rightW C X (j::w) = (rightS C (X j)).comp (rightW C X w) := by
  simp [rightW]
  rfl

theorem rightW_test (X : ι → L) (w : List ι) (φ : Kernel e) :
    rightW C X w (asSchwartz φ) = asSchwartz (rightK C.smooth X w φ) := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    rw [rightW_cons,ContinuousLinearMap.comp_apply,ih,rightS_test,rightK_cons C.smooth X j w]
    rfl

theorem rightW_push (A : GradedScale e) {X : ι → L} {a : ι → ℕ}
    (hX : ∀ j r, A.act r (X j) = r ^ a j • X j) (w : List ι) {r : ℝ} (hr : 0 < r)
    (f : 𝓢(L, ℝ)) :
    rightW C X w (A.push hr f) = (r ^ degree a w)⁻¹ • A.push hr (rightW C X w f) := by
  induction w with
  | nil => simp [rightW,degree_nil]
  | cons j w ih =>
    rw [rightW_cons,ContinuousLinearMap.comp_apply,ih,map_smul,
      rightS_push C A hr (hX j),smul_smul,degree_cons,pow_add,mul_inv,mul_comm,
      ContinuousLinearMap.comp_apply]

theorem length_le_degree {a : ι → ℕ} (h : ∀ j, 0 < a j) (w : List ι) : w.length ≤ degree a w := by
  induction w with
  | nil => exact le_rfl
  | cons j w ih => rw [degree_cons,List.length_cons]; have := h j; omega

omit [FiniteDimensional ℝ L] in
theorem rightK_cancels {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} (H : Stratified e δ i c)
    [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    {ν : Measure L} [IsAddHaarMeasure ν] {m : ℕ}
    (X : ι → L) (w : List ι) (le : c*(m-1)+1 ≤ w.length) (φ : Kernel e) :
    Cancels ν m (rightK H.smooth X w φ) := by
  have h : WordCancel (stratifiedLaw H) i w.length (reflect (rightK H.smooth X w φ)) := by
    clear le
    induction w with
    | nil => exact WordCancel.trivial _ _ _
    | cons j w ih =>
      rw [List.length_cons,rightK_cons H.smooth X j w,mul_apply_eq_comp]
      change WordCancel _ _ _ (reflect (reflect (testField (stratifiedLaw H) univ (X j)
        (reflect (rightK H.smooth X w φ)))))
      rw [reflect_twice]
      exact ih.anyField H _
  simpa only [reflect_twice] using
    (show Cancels ν m _ from h.ordinary H le).reflect

end QINilpotent.PaperI.Estimates
