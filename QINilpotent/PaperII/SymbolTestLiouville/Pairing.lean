module

public import QINilpotent.PaperII.SymbolTestField.Result
public import QINilpotent.PaperII.Assignment.Flow

/-! The bounded Liouville argument on measurable coefficient functions. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolTest
open Forms Weak FiniteType MeasureTheory Measure
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    {u : G → ℝ} {a : Functional e univ} {v : L} {m : ℕ} {l : smoothLaw e}

def Represents (vol : Measure G) (a : Functional e univ) (u : G → ℝ) :=
  ∀ φ : Kernel e, a φ = ((∫ x, φ.val x * u x ∂vol : ℝ) : ℂ)

theorem Represents.moves [LocallyCompactSpace G] (h : Represents vol a u) (hu : LocalField vol u)
    (l : smoothLaw e) (v : L) : Weak.moves l v a := by
  intro φ t
  have p := moving_local l v φ hu.integrable t
  have d := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t p
  rw [weakField_apply,shift_commute]
  unfold Represents at h
  simpa only [h,Complex.ofRealCLM_apply,Complex.ofReal_neg,Function.comp_def] using! d

variable [IsMulRightInvariant vol]

theorem Represents.bounded (h : Represents vol a u) {C : ℝ}
    (hu : ∀ᵐ x ∂vol, ‖u x‖ ≤ C) (l : smoothLaw e) (v : L) : boundedOrbit l v a := by
  intro φ
  refine ⟨(∫ x, ‖φ.val x‖ ∂vol) * C,fun t => ?_⟩
  let ψ := Weak.shift l v t φ
  have eq : (∫ x, ‖ψ.val x‖ ∂vol) = ∫ x, ‖φ.val x‖ ∂vol :=
    integral_mul_right_eq_self (μ := vol) (fun x => ‖φ.val x‖) _
  rw [h,Complex.norm_real,← eq,← integral_mul_const]
  have int := (test_cont ψ).integrable_of_hasCompactSupport (μ := vol) (test_compact ψ)
  apply norm_integral_le_of_norm_le (int.norm.mul_const C)
  filter_upwards [hu] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)

theorem Represents.annihilates [LocallyCompactSpace G] (h : Represents vol a u) (hu : LocalField vol u) {C : ℝ}
    (b : ∀ᵐ x ∂vol, ‖u x‖ ≤ C) (z : (weakField l univ v ^ m) a = 0) :
    Assignment.annihilates vol e v u := by
  intro φ
  have d := h.moves hu l v
  have q := d.constant (h.bounded b l v) z φ
  have p := d φ 0
  rw [show (fun t => a (Weak.shift l v t φ)) = fun _ => a φ from funext q,
    shift_zero,weakField_apply,h (testField l univ v φ)] at p
  have e := p.unique (hasDerivAt_const _ _)
  rw [neg_eq_zero,Complex.ofReal_eq_zero] at e
  exact e

end SymbolTest

end QINilpotent.PaperII
