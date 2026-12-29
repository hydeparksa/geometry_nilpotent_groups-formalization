module

public import QINilpotent.PaperII.Polynomial.ChartTest

/-! Multiplication of a test or a functional by a smooth real
coefficient. The ordinary derivative satisfies the product rule and
the constant directions commute. -/
@[expose] public section
namespace QINilpotent.PaperII.Weak
open Module MeasureTheory Measure Filter Topology Set Metric
open scoped ContDiff

variable {G L : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {Ω : Set G}
    {p : L → ℝ} (hp : ContDiff ℝ ∞ p)

def timesTest (hp : ContDiff ℝ ∞ p) : End ℝ (Test e Ω) where
  toFun φ := ofChart (fun x => p x * value φ x) (hp.mul (value_smooth φ))
    (value_compact φ).mul_left (tsupport_mul_subset_right.trans (value_support φ))
  map_add' φ ψ := by
    apply value_ext
    intro x
    change value _ x = value _ x + value _ x
    rw [value_ofChart,value_ofChart,value_ofChart]
    exact mul_add _ _ _
  map_smul' r φ := by
    apply value_ext
    intro x
    change value _ x = r • value _ x
    rw [value_ofChart,value_ofChart]
    exact mul_left_comm _ _ _

theorem timesTest_value (φ : Test e Ω) (x : L) :
    value (timesTest hp φ) x = p x * value φ x := by simp [timesTest,ofChart,value]

theorem timesTest_support (φ : Test e Ω) :
    tsupport (value (timesTest hp φ)) ⊆ tsupport p ∩ tsupport (value φ) := by
  simp_rw [funext (timesTest_value hp φ)]
  exact subset_inter tsupport_mul_subset_left tsupport_mul_subset_right

noncomputable def times (hp : ContDiff ℝ ∞ p) : End ℂ (Functional e Ω) where
  toFun F := F.comp (timesTest hp)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem times_apply (F : Functional e Ω) (φ : Test e Ω) :
    times hp F φ = F (timesTest hp φ) := rfl

noncomputable def direction {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (v : L) (f : L → Y) (x : L) := fderiv ℝ f x v

theorem smooth_direction {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : L → Y} (hf : ContDiff ℝ ∞ f) (v : L) : ContDiff ℝ ∞ (direction v f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem ordinary_times (v : L) (φ : Test e Ω) :
    ordinary v (timesTest hp φ) = timesTest (smooth_direction hp v) φ + timesTest hp (ordinary v φ) := by
  apply value_ext
  intro x
  change value _ x = value _ x + value _ x
  rw [ordinary_value,funext (timesTest_value hp φ),timesTest_value,timesTest_value,ordinary_value]
  change fderiv ℝ (p * value φ) x v = _ + _
  rw [fderiv_mul (hp.differentiable (by simp) _) ((value_smooth φ).differentiable (by simp) _),
    add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,add_comm,mul_comm (value φ x)]
  rfl

theorem weakOrd_times (v : L) (F : Functional e Ω) :
    weakOrd e Ω v (times hp F) = times (smooth_direction hp v) F + times hp (weakOrd e Ω v F) := by
  ext φ
  simp only [weakOrd_apply,times_apply,LinearMap.add_apply,ordinary_times,map_add]
  abel

theorem ordinary_comm (v w : L) (φ : Test e Ω) :
    ordinary v (ordinary w φ) = ordinary w (ordinary v φ) := by
  apply value_ext
  intro x
  have sm := value_smooth φ
  have d := (sm.fderiv_right (by simp : ∞ + 1 ≤ ∞)).differentiable (by simp) x
  simp only [ordinary_value,funext (ordinary_value w φ),funext (ordinary_value v φ),
    fderiv_clm_apply d (differentiableAt_const _),fderiv_fun_const,
    ContinuousLinearMap.comp_zero,zero_add]
  exact (sm.contDiffAt (x := x) |>.isSymmSndFDerivAt (by simp)).eq v w

theorem weakOrd_comm (v w : L) (F : Functional e Ω) :
    weakOrd e Ω v (weakOrd e Ω w F) = weakOrd e Ω w (weakOrd e Ω v F) := by
  ext φ
  rw [weakOrd_apply,weakOrd_apply,weakOrd_apply,weakOrd_apply,ordinary_comm]

end QINilpotent.PaperII.Weak
