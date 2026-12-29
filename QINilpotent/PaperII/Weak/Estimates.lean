module

public import QINilpotent.PaperII.Weak.Bounded

/-! The derivative of a Lipschitz function along a horizontal line
has bounded test pairings. Once identified with a finite difference,
it has bounded pairings along every other horizontal line too. -/
@[expose] public section
namespace QINilpotent.PaperII.Weak
open Module MeasureTheory Measure NNReal

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {D : Dilations G} (P : Horizontal e D V)

def right (f : C(G, ℝ)) (x : G) : C(G, ℝ) :=
  ⟨fun y => f (y*x),f.continuous.comp (continuous_id.mul continuous_const)⟩

theorem right_apply (f : C(G, ℝ)) (x y : G) : right f x y = f (y*x) := rfl

variable [MeasurableSpace G] [BorelSpace G] (ρ : Measure G) [IsFiniteMeasureOnCompacts ρ]
    (law : smoothLaw e)

omit [IsTopologicalGroup G] in
theorem regular_bound (φ : Test e Set.univ) (f : C(G, ℝ)) {C : ℝ} (h : ∀ x, ‖f x‖ ≤ C) :
    ‖regular ρ e Set.univ f φ‖ ≤ (∫ x, ‖φ.val x‖ ∂ρ) * C := by
  rw [regular_apply,Complex.norm_real,← integral_mul_const]
  have int := (test_cont φ).integrable_of_hasCompactSupport (μ := ρ) (test_compact φ)
  apply norm_integral_le_of_norm_le (int.norm.mul_const C)
  filter_upwards with x
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)

variable [IsMulRightInvariant ρ]

theorem right_pair (v : L) (t : ℝ) (φ : Test e Set.univ) (f : C(G, ℝ)) :
    regular ρ e Set.univ f (shift law v t φ) =
    regular ρ e Set.univ (right f (e.exp (t • v))) φ :=
  regular_shift law ρ v t φ f

theorem regular_bounded (v : L) {f : C(G, ℝ)} {C : ℝ} (h : ∀ x, ‖f x‖ ≤ C) :
    boundedOrbit law v (regular ρ e Set.univ f) := by
  intro φ
  refine ⟨(∫ x, ‖φ.val x‖ ∂ρ) * C,fun t => ?_⟩
  rw [right_pair]
  exact regular_bound ρ φ _ fun _ => h _

variable [IsIsometricSMul G G] {K : ℝ≥0} {f : C(G, ℝ)}

theorem pairing_lipschitz (hf : LipschitzWith K f) (v : L) {J : ℝ≥0}
    (hv : LipschitzWith J (fun t : ℝ => e.exp (t • v))) (φ : Test e Set.univ) :
    ∃ B, LipschitzWith B (fun t => regular ρ e Set.univ f (shift law v t φ)) := by
  let I : ℝ≥0 := ⟨∫ x, ‖φ.val x‖ ∂ρ,integral_nonneg (fun _ => norm_nonneg _)⟩
  refine ⟨I * (K * J),LipschitzWith.of_dist_le_mul fun s t => ?_⟩
  rw [dist_eq_norm_sub,right_pair,right_pair,← LinearMap.sub_apply,← map_sub,NNReal.coe_mul,
    mul_assoc]
  apply regular_bound
  intro x
  rw [_root_.sub_apply,right_apply,right_apply,← dist_eq_norm_sub,NNReal.coe_mul,mul_assoc]
  refine (hf.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
  rw [dist_mul_left]
  exact hv.dist_le_mul s t

theorem derivative_bounded (hf : LipschitzWith K f) (v : V) :
    boundedOrbit law (P.incl v)
      (weakField law Set.univ (P.incl v) (regular ρ e Set.univ f)) := by
  intro φ
  have line := (P.lines ⊤).lip ⟨v,Submodule.mem_top⟩
  change LipschitzWith _ (fun t : ℝ => e.exp (P.incl (t • v))) at line
  simp only [map_smul] at line
  obtain ⟨C,hC⟩ := pairing_lipschitz ρ law hf _ line φ
  refine ⟨C,fun t => ?_⟩
  rw [← (moving_test ρ law f _ _ t).deriv]
  exact norm_deriv_le_of_lipschitz hC

omit [MeasurableSpace G] [BorelSpace G] in
theorem difference_bound (hf : LipschitzWith K f) (a x : G) :
    ‖(right f a - f) x‖ ≤ (K : ℝ) * dist a 1 := by
  rw [_root_.sub_apply,right_apply,← dist_eq_norm_sub]
  have h := hf.dist_le_mul (x*a) (x*1)
  rwa [dist_mul_left,mul_one] at h

end QINilpotent.PaperII.Weak
