module

public import QINilpotent.PaperI.EstimateEnergy.Evaluation
public import QINilpotent.PaperI.EstimateTests.Fields
public import Mathlib.Data.Set.Finite.List

/-!
# Ordinary derivatives in an invariant frame

In exponential coordinates the left logarithmic differential changes
ordinary directions into invariant ones. Its coordinate functions and all
their derivatives are bounded on the unit ball.
-/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Heat.Energy
open Set MeasureTheory Measure Metric Module PaperII PaperII.Weak
open scoped ContDiff

variable {G L ι : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} (b : Basis ι ℝ L)

/-- Apply the left invariant derivatives in the order listed. -/
noncomputable def frameWord (e : ExpChart G L) (b : Basis ι ℝ L)
    (w : List ι) (f : L → ℝ) : L → ℝ :=
  w.foldl (fun g i => leftDeriv e (b i) g) f

variable (law : smoothLaw e)

include law in
theorem frameWord_smooth (w : List ι) {f : L → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (frameWord e b w f) := by
  induction w generalizing f with
  | nil => exact hf
  | cons i w ih => exact ih (smooth_leftDeriv law hf (b i))

variable [FiniteDimensional ℝ L] [Fintype ι]

private noncomputable def coframe (e : ExpChart G L) (i : ι) (x : L) : L →L[ℝ] ℝ :=
  (b.coord i).toContinuousLinearMap.comp (e.dexp x)

include law in
private theorem ordinary_frame {f : L → ℝ} (hf : ContDiff ℝ ∞ f) :
    fderiv ℝ f = fun x => ∑ i, leftDeriv e (b i) f x • coframe b e i x := by
  funext x
  apply ContinuousLinearMap.ext
  intro v
  change direction v f x = ContinuousLinearMap.apply ℝ ℝ v _
  rw [← frame_ordinary law hf, _root_.map_sum]
  let T := gradient e (f ∘ e.exp.symm) (e.exp x)
  change T (e.dexp x v) = ∑ i, T (b i) * b.repr (e.dexp x v) i
  simpa only [_root_.map_sum,map_smul,smul_eq_mul,mul_comm] using
    (congrArg T (b.sum_repr (e.dexp x v))).symm

include law b in
/-- A common pointwise bound on words controls all coordinate derivatives
through the same order, uniformly on the closed unit ball. -/
theorem frame_bound (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {f : L → ℝ}, ContDiff ℝ ∞ f → ∀ {x : L}, x ∈ closedBall 0 1 →
      ∀ {A : ℝ}, (∀ w : List ι, w.length ≤ n → |frameWord e b w f x| ≤ A) →
      ∀ j ≤ n, ‖iteratedFDeriv ℝ j f x‖ ≤ C * A := by
  induction n with
  | zero =>
    refine ⟨1,le_rfl,fun {f} _ {x} _ {A} bound j hj => ?_⟩
    rw [Nat.eq_zero_of_le_zero hj,norm_iteratedFDeriv_zero,Real.norm_eq_abs,one_mul]
    exact bound [] le_rfl
  | succ n ih =>
    obtain ⟨C,hC,step⟩ := ih
    have hc (i : ι) : ContDiff ℝ ∞ (coframe b e i) :=
      contDiff_const.clm_comp (ExpChart.smooth_dexp law)
    choose D hD coeff using fun i => compact_jets (hc i) (isCompact_closedBall (0 : L) 1) n
    let B : ℝ := max 1 (∑ i, 2^n * C * D i)
    refine ⟨B,le_max_left _ _,fun {f} hf {x} hx {A} bound j hj => ?_⟩
    have ha : 0 ≤ A := (abs_nonneg _).trans (bound [] (by simp))
    cases j with
    | zero =>
      rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs]
      exact (bound [] (by simp)).trans (le_mul_of_one_le_left ha (le_max_left _ _))
    | succ k =>
      have hk := Nat.le_of_succ_le_succ hj
      let F (i : ι) := leftDeriv e (b i) f
      have hF (i : ι) : ContDiff ℝ ∞ (F i) := smooth_leftDeriv law hf _
      have hsum : ∀ i ∈ (Finset.univ : Finset ι),
          ContDiff ℝ k (fun y => F i y • coframe b e i y) := fun i _ =>
        ((hF i).smul (hc i)).of_le (by simp)
      rw [← norm_iteratedFDeriv_fderiv, ordinary_frame b law hf,
        iteratedFDeriv_fun_sum_apply (fun i hi => (hsum i hi).contDiffAt)]
      apply (norm_sum_le _ _).trans
      apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) ha)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      apply (norm_iteratedFDeriv_smul_le (hF i) (hc i) x (by simp : (k : ℕ∞ω) ≤ ∞)).trans
      have le : ∀ w : List ι, w.length ≤ n → |frameWord e b w (F i) x| ≤ A :=
        fun w hw => bound (i :: w) (Nat.succ_le_succ hw)
      rw [show (2:ℝ)^n * C * D i * A = 2^n * (C*A) * D i by ring]
      exact leibniz_bound hk (f := fun l => ‖iteratedFDeriv ℝ l (F i) x‖)
        (g := fun l => ‖iteratedFDeriv ℝ l (coframe b e i) x‖)
        (fun l hl => ⟨norm_nonneg _,step (hF i) hx le l (hl.trans hk)⟩)
        (fun l hl => ⟨norm_nonneg _,coeff i l (hl.trans hk) _ hx⟩)

/-- The finite list of tests needed for the estimate, including the empty word. -/
noncomputable def frameWords (ι : Type*) [Fintype ι] (n : ℕ) : Finset (List ι) :=
  (List.finite_length_le ι n).toFinset

@[simp] theorem mem_frameWords {w : List ι} {n : ℕ} :
    w ∈ frameWords ι n ↔ w.length ≤ n := by simp [frameWords]

variable [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsAddHaarMeasure ν]

include b law in
/-- Each ordinary derivative through order `n` is bounded in local L² by
the sum of local L² norms of invariant derivatives of order at most `n`. -/
theorem frame_local (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {f : L → ℝ}, ContDiff ℝ ∞ f → ∀ j ≤ n,
      localNorm ν (fun x => ‖iteratedFDeriv ℝ j f x‖) ≤
        C * ∑ w ∈ frameWords ι n, localNorm ν (frameWord e b w f) := by
  obtain ⟨C,hC,step⟩ := frame_bound b law n
  refine ⟨C,hC,fun {f} hf j hj => ?_⟩
  let W := frameWords ι n
  let F (w : List ι) := frameWord e b w f
  let R (x : L) := ∑ w ∈ W, (F w x)^2
  have int (w : List ι) : IntegrableOn (fun x => (F w x)^2) (closedBall 0 1) ν :=
    ((frameWord_smooth b law w hf).continuous.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  have sup (x : L) (hx : x ∈ closedBall 0 1) :
      ‖iteratedFDeriv ℝ j f x‖^2 ≤ C^2 * R x := by
    have le (w : List ι) (hw : w.length ≤ n) : |frameWord e b w f x| ≤ Real.sqrt (R x) := by
      apply Real.le_sqrt_of_sq_le
      rw [sq_abs]
      exact Finset.single_le_sum (f := fun u => (F u x)^2) (fun u _ => sq_nonneg _) (mem_frameWords.mpr hw)
    have h := pow_le_pow_left₀ (norm_nonneg _) (step hf hx le j hj) 2
    rwa [mul_pow,Real.sq_sqrt (show 0 ≤ R x from Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h
  have hi := ((hf.continuous_iteratedFDeriv (m := j) (by simp)).norm.pow 2).continuousOn.integrableOn_compact
    (μ := ν) (isCompact_closedBall (0 : L) 1)
  have p := setIntegral_mono_on hi
    ((integrable_finsetSum W (f := fun w x => (F w x)^2) (fun w _ => int w)).const_mul (C^2))
    measurableSet_closedBall sup
  rw [integral_const_mul, integral_finsetSum _ (fun w _ => int w)] at p
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (zero_le_one.trans hC) (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _),?_⟩
  rw [mul_pow]
  apply p.trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply le_trans _ (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => Real.sqrt_nonneg _))
  apply Finset.sum_le_sum
  intro w _
  exact le_of_eq (Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))).symm

include b law in
/-- Point evaluation with a common bound for the finitely many invariant
derivatives of orders up to the dimension plus one. -/
theorem frame_evaluation :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : L → ℝ}, ContDiff ℝ ∞ f → ∀ {A : ℝ},
      (∀ w : List ι, w.length ≤ finrank ℝ L + 1 → localNorm ν (frameWord e b w f) ≤ A) →
      |f 0| ≤ C * A := by
  let n := finrank ℝ L + 1
  let W := frameWords ι n
  let v := Real.sqrt (ν.real (closedBall (0 : L) 1))
  have hv : 0 < v := Real.sqrt_pos.mpr
    (ENNReal.toReal_pos (measure_closedBall_pos ν 0 one_pos).ne' measure_closedBall_lt_top.ne)
  have hw : 0 < W.card := Finset.card_pos.mpr ⟨[],mem_frameWords.mpr (by simp)⟩
  obtain ⟨C,hC,le⟩ := frame_local b law ν n
  have hp := zero_lt_one.trans_le hC
  refine ⟨((n+1 : ℕ) * C * W.card) / v, by positivity, fun {f} hf {A} bound => ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hv, mul_comm _ v]
  apply (evaluation ν hf).trans
  have sum : (∑ w ∈ W, localNorm ν (frameWord e b w f)) ≤ W.card • A :=
    Finset.sum_le_card_nsmul _ _ _ (fun w hw' => bound w (mem_frameWords.mp hw'))
  apply le_trans (Finset.sum_le_card_nsmul _ _ (C * (W.card • A)) (fun j hj =>
    (le hf j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).trans (mul_le_mul_of_nonneg_left sum hp.le)))
  rw [Finset.card_range,nsmul_eq_mul,nsmul_eq_mul]
  simp only [mul_assoc]
  exact le_rfl

end QINilpotent.PaperI.Estimates.Heat.Energy
