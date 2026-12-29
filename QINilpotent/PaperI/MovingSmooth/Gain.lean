module

public import QINilpotent.PaperI.MovingSmooth.Raw
public import QINilpotent.PaperI.MovingSmooth.Character

/-! Paper I §18, eq:orderedder. A prescribed later direction gives extra decay in the ordered second derivative. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric Measure
open scoped NNReal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} (W : Free.Model V n)
    [MeasurableSpace W.G] [BorelSpace W.G] (μ : Measure W.G)
    [IsHaarMeasure μ] [IsInvInvariant μ] [IsMulRightInvariant μ]

variable {ι : Type*} [Fintype ι] [FiniteDimensional ℝ V] (b : Basis ι ℝ V) (j : ι)

omit [Fintype ι] [FiniteDimensional ℝ V] [IsMulRightInvariant μ] in
theorem cut_retract (φ : Kernel W.e) {f : W.G → ℝ} (hf : Continuous f) :
    test μ (cut W (b j) φ) (fun y => f (retract W b j 0 y)) = 0 := by
  apply vanishes μ W.H.smooth _ _ (hf.comp (retract_cont W b j 0))
  intro t y
  simp only [Function.comp_apply,map_mul,retract_axis,one_mul]

theorem slow_test (φ : Kernel W.e) (u : V)
    {ν B : ℝ} (hp : 0 < ν) (hn : ν < 1) (hB : 0 ≤ B) (K : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : W.G → ℝ} {a : ℝ}, LipschitzWith K f → Slow W b j f a ν B →
    ∀ r : ℝ, 1 ≤ r → ∀ x,
      |smoothAt W μ (cut W (b j) (cut W u φ)) r f x| ≤ C * r^(1-gain n ν) := by
  let ψ := cut W (b j) (cut W u φ)
  obtain ⟨C,hC,h⟩ := oscillation W b j hp hn hB K (test_compact ψ)
  have hc := OrthogonalAction.cost_nonneg μ ψ
  refine ⟨OrthogonalAction.cost μ ψ * C,by positivity,?_⟩
  intro f a lip slow r hr x
  have hr' := zero_lt_one.trans_le hr
  let F (z : W.G) := adjusted W b j f a (x * W.D.δ r z)
  have hf : Continuous F :=
    (lip.continuous.sub (continuous_const.mul (character_cont W (b.coord j)))).comp
      (continuous_const.mul (W.D.continuous hr'))
  have hg : Continuous (fun y => F (retract W b j 0 y)) :=
    hf.comp (retract_cont W b j 0)
  have he := test_sub μ ψ hf hg
  rw [cut_retract W μ b j _ hf,sub_zero] at he
  rw [← smooth_adjusted W μ b j _ _ _ hr' x lip.continuous a]
  change |test μ ψ F| ≤ _
  rw [← he,mul_assoc]
  exact test_le μ ψ (hf.sub hg) (h lip slow r hr x)

theorem mixed_strict (φ : Kernel W.e) (u : V)
    {ν B : ℝ} (hp : 0 < ν) (hn : ν < 1) (hB : 0 ≤ B) (K : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : W.G → ℝ} {a : ℝ}, LipschitzWith K f → Slow W b j f a ν B →
    ∀ r : ℝ, 1 ≤ r → ∀ x,
      |mixed W μ φ r u (b j) f x| ≤ C / r^(1+gain n ν) := by
  obtain ⟨C,hC,h⟩ := slow_test W μ b j φ u hp hn hB K
  refine ⟨C,hC,?_⟩
  intro f a lip slow r hr x
  have hr' := zero_lt_one.trans_le hr
  rw [mixed,grad,abs_mul,abs_mul,abs_of_pos (inv_pos.mpr hr')]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h lip slow _ hr x)
    (inv_pos.mpr hr').le) (inv_pos.mpr hr').le).trans_eq ?_
  rw [Real.rpow_sub hr',Real.rpow_add hr',Real.rpow_one]
  field_simp

end QINilpotent.PaperI.Moving
