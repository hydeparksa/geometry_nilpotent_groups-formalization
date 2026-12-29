module

public import QINilpotent.PaperI.EstimateField.Word
public import QINilpotent.PaperI.EstimateRapid.Tensor

/-! Support control and finite derivative costs of reflected words. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} [IsTopologicalGroup G]
    {K : Set L} {φ : Kernel e} {n : ℕ} {B : ℝ} {ι : Type*}

open OrthogonalAction

theorem Supported.reflect (h : Supported K φ) :
    Supported ((fun x => -x) '' K) (OrthogonalAction.reflect φ) := by
  have sub : tsupport (value (OrthogonalAction.reflect φ)) ⊆
      (fun x => -x) ⁻¹' tsupport (value φ) := by
    apply closure_minimal _ ((isClosed_tsupport _).preimage continuous_neg)
    intro x hx
    apply subset_closure
    change value φ (-x) ≠ 0
    rw [← reflect_value]
    exact hx
  exact fun x hx => ⟨-x,h (sub hx),neg_neg x⟩

theorem SmallTest.reflect (h : SmallTest n B φ) :
    SmallTest n B (OrthogonalAction.reflect φ) := by
  intro j hj x
  let T := -(ContinuousLinearMap.id ℝ L)
  have ht : ‖T‖ ≤ 1 := T.opNorm_le_bound zero_le_one (by intro y; simp [T])
  rw [funext (reflect_value φ)]
  exact (jet_contraction (value_smooth φ) T ht x j).trans (h j hj _)

theorem Supported.rightK (h : Supported K φ) (law : smoothLaw e) (X : ι → L) (w : List ι) :
    Supported K (Estimates.rightK law X w φ) := by
  induction w with
  | nil => exact h
  | cons j w ih =>
    rw [rightK_cons,mul_apply_eq_comp]
    exact (((ih.reflect.field law (X j)).reflect).mono (by
      rintro x ⟨y,⟨z,hz,rfl⟩,rfl⟩
      simpa using hz))

theorem rightK_size (law : smoothLaw e) (X : ι → L) (w : List ι) (hK : IsCompact K) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : ℝ} {φ : Kernel e}, Supported K φ →
      SmallTest (n+w.length) A φ → SmallTest n (C*A) (rightK law X w φ) := by
  induction w generalizing n with
  | nil => exact ⟨1,zero_lt_one,fun {_ _} _ h => by simpa [rightK] using h⟩
  | cons j w ih =>
    obtain ⟨D,hD,d⟩ := field_size law (hK.image continuous_neg) n (X j)
    obtain ⟨E,hE,b⟩ := ih (n+1)
    refine ⟨D*E,mul_pos hD hE,fun {A φ} hs h => ?_⟩
    rw [rightK_cons,mul_apply_eq_comp,mul_assoc]
    rw [List.length_cons,show n + (w.length+1) = n+1+w.length by omega] at h
    exact (d (hs.rightK law X w).reflect (b hs h).reflect).reflect

end QINilpotent.PaperI.Estimates
