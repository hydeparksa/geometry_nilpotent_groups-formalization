module

public import QINilpotent.PaperI.EstimateEnergy.Centred
public import QINilpotent.PaperII.Weak.Integration
public import QINilpotent.PaperII.Volume.Haar

/-! Translations, reflection and invariant derivatives preserve centring. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Heat.Energy
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap
open OrthogonalAction

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c)

variable [MeasurableSpace L] [BorelSpace L] {ν : Measure L} [IsAddHaarMeasure ν]
    {φ : Kernel e} {m : ℕ} (δ : Dilations G)

theorem Centred.reflect (h : Centred ν m φ) :
    Centred ν m (OrthogonalAction.reflect φ) := by
  intro u v inv p hp
  rw [reflect_moment]
  cases inv
  · simpa using h u v true p hp
  · simpa using h u v false p hp

include δ in
theorem Centred.field (law : smoothLaw e) (h : Centred ν m φ) (w : L) :
    Centred ν m (testField law univ w φ) := by
  intro u v inv p hp
  let _ : MeasurableSpace G := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  let _ : SecondCountableTopology G := e.exp.symm.secondCountableTopology
  let ρ := ν.map e.exp
  have : IsHaarMeasure ρ := haar_exp e δ law ν
  have : IsMulRightInvariant ρ := haar_right e δ ρ law
  let f : C(G,ℂ) := ⟨fun y => p (e.exp.symm
    (e.exp u * (if inv then y⁻¹ else y) * e.exp v)),by
      cases inv <;> simp only [Bool.false_eq_true,↓reduceIte] <;> have := hp.smooth.continuous <;> fun_prop⟩
  have zero (t : ℝ) :
      ∫ y, (Weak.shift law w t φ).val y • f y ∂ρ = 0 := by
    rw [← integral_mul_right_eq_self (fun y => (Weak.shift law w t φ).val y • f y)
      (e.exp (t • w))]
    unfold ρ
    rw [e.exp.measurableEmbedding.integral_map]
    simp only [Weak.shift_val,neg_smul,exp_neg,mul_inv_cancel_right]
    cases inv
    · simpa [f,value,ExpChart.product,mul_assoc] using h u (e.product (t • w,v)) false p hp
    · simpa [f,value,ExpChart.product,mul_assoc,exp_neg] using
        h (e.product (u,-(t • w))) v true p hp
  have d := moving_vector ρ law f w φ 0
  simp_rw [zero] at d
  have k := d.unique (hasDerivAt_const (0:ℝ) (0:ℂ))
  rw [Weak.shift_zero] at k
  unfold ρ at k
  rw [e.exp.measurableEmbedding.integral_map] at k
  cases inv <;> simpa [value,ExpChart.product,f,exp_neg,neg_smul,integral_neg] using k

include δ in
theorem Centred.word (law : smoothLaw e) (h : Centred ν m φ) {ι : Type*}
    (X : ι → L) (w : List ι) : Centred ν m (rightK law X w φ) := by
  induction w with
  | nil => exact h
  | cons j w ih =>
    rw [rightK_cons,mul_apply_eq_comp]
    exact (ih.reflect.field δ law (X j)).reflect

end QINilpotent.PaperI.Estimates.Heat.Energy
