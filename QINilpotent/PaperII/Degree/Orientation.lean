module

public import QINilpotent.PaperII.Degree.Tangent
public import QINilpotent.PaperII.Shared.Iteration

/-! Paper II, red:orientation. Orientation preservation means degree
one, computed by the ordinary degree integral of sufficiently close
smooth maps as in smooth_comparison. The sign of a single Pansu
differential determines the orientation everywhere. -/
@[expose] public section
namespace QINilpotent.PaperII.Degree
open Module MeasureTheory Measure Filter Topology Set Metric Forms Weak
open scoped ContDiff
open Stratified

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {B : G ≃ G} {K J : NNReal} {x : G}

include H in
theorem orientation_at (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm)
    (hx : pansuAt D B x) : hasDegree μ e D B 1 ↔ 0 < signed e D B x := by
  obtain ⟨ne,d⟩ := tangent_degree H μ hf hi hx
  constructor
  · intro h
    rcases ne.lt_or_gt with neg|pos
    · have eq := hasDegree.unique μ d h
      rw [abs_of_neg neg,div_neg,div_self ne] at eq
      norm_num at eq
    · exact pos
  · intro h
    rwa [abs_of_pos h,div_self ne] at d

include H in
theorem shift_degree (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm) (y : G) :
    hasDegree μ e D (PaperII.shift B y) 1 := by
  let P (t : unitInterval) := PaperII.shift B (slide e y t)
  let Q (t : unitInterval) := PaperII.shift B (slide e y t)⁻¹
  have lip (t) : LocallyLipschitz (P t) :=
    (hf.comp ((isometry_mul_left (slide e y t)).lipschitzWith.comp hi)).locallyLipschitz
  have ct : Continuous (Function.uncurry P) := hf.continuous.comp
    (((slide_continuous e y).comp continuous_fst).mul (hi.continuous.comp continuous_snd))
  have inv : Continuous (Function.uncurry Q) := hf.continuous.comp
    (((slide_continuous e y).comp continuous_fst).inv.mul (hi.continuous.comp continuous_snd))
  have pr : uniformlyProper P := uniformlyProper_of_inverse
    (by intro t x; simp [P,Q,PaperII.shift]) inv
  have eq0 : P 0 = id := by funext x; simp [P,PaperII.shift,slide_zero]
  have eq1 : P 1 = PaperII.shift B y := by simp [P,slide_one]
  rw [← eq1]
  apply degree_invariant H μ lip ct pr 0 1
  rw [eq0]
  exact degree_id μ e D

include H in
theorem red_orientation (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm) :
    (hasDegree μ e D B 1 → ∀ x, pansuAt D B x → 0 < signed e D B x) ∧
    (∀ y : G, hasDegree μ e D (PaperII.shift B y) 1) :=
  ⟨fun h _ hx => (orientation_at H μ hf hi hx).mp h,shift_degree H μ hf hi⟩

end QINilpotent.PaperII.Degree
