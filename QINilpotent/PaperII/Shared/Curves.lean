module

public import QINilpotent.PaperII.Shared.Normalisers
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! Paper II §2, red:normal. Integration of the tangency condition along
one Lipschitz curve. At each step down the normaliser tower, distance
to the smaller subgroup has derivative zero almost everywhere. -/
@[expose] public section
namespace QINilpotent.PaperII
open MeasureTheory Filter Topology NNReal Metric Subgroup

theorem scalar_constant {f : ℝ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (h : ∀ᵐ t : ℝ, HasDerivAt f 0 t) (s t : ℝ) : f t = f s := by
  have ac : AbsolutelyContinuousOnInterval f s t :=
    hf.lipschitzOnWith.absolutelyContinuousOnInterval
  rw [← sub_eq_zero, ← ac.integral_deriv_eq_sub]
  have eq : (∫ x in s..t, deriv f x) = ∫ _ in s..t, (0 : ℝ) :=
    intervalIntegral.integral_congr_ae (h.mono fun _ hx _ => hx.deriv)
  simp [eq]

variable {G : Type*} [Group G] [MetricSpace G]

/-- At scale h there is a comparison point in the current left coset
whose distance to the curve is o(|h|). -/
def tangent (H : Subgroup G) (c : ℝ → G) (t : ℝ) : Prop :=
  ∃ v : ℝ → G, (∀ h, v h ∈ H) ∧ Tendsto
    (fun h => |h|⁻¹ * dist (c (t+h)) (c t * v h)) (𝓝[≠] (0 : ℝ)) (𝓝 0)

variable {c : ℝ → G} {H J : Subgroup G} {s t : ℝ}

theorem tangent.mono (ht : tangent H c t) (inc : H ≤ J) : tangent J c t := by
  obtain ⟨v,hv,he⟩ := ht
  exact ⟨v,fun h => inc (hv h),he⟩

variable [IsIsometricSMul G G]

theorem tangent.deriv (ht : tangent H c t) (hn : (c s)⁻¹ * c t ∈ normalizer (H : Set G)) :
    HasDerivAt (fun r => infDist ((c s)⁻¹ * c r) (H : Set G)) 0 t := by
  obtain ⟨v,hv,he⟩ := ht
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  refine squeeze_zero_norm (fun h => ?_) he
  let a := (c s)⁻¹ * c t
  have hm : a * v h * a⁻¹ ∈ H := (mem_normalizer_iff.mp hn _).mp (hv h)
  have eq : infDist ((c s)⁻¹ * (c t * v h)) (H : Set G) = infDist a (H : Set G) := by
    simpa [a, mul_assoc] using infDist_left hm a
  have b := (lipschitz_infDist_pt (H : Set G)).dist_le_mul
    ((c s)⁻¹ * c (t+h)) ((c s)⁻¹ * (c t * v h))
  rw [eq, dist_mul_left, NNReal.coe_one, one_mul] at b
  rw [norm_smul, norm_inv, Real.norm_eq_abs, ← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left b (by positivity)

variable [IsTopologicalGroup G] {K : ℝ≥0} {L : Type*}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} (T : Triangular e)

include T in
theorem curve_in_coset (hc : LipschitzWith K c) (closed : IsClosed (H : Set G))
    (ht : ∀ᵐ t : ℝ, tangent H c t) (s t : ℝ) : (c s)⁻¹ * c t ∈ H := by
  let P (J : Subgroup G) := (∀ᵐ u : ℝ, tangent J c u) → ∀ u, (c s)⁻¹ * c u ∈ J
  suffices P H from this ht t
  apply normaliser_induction T (P := P) (fun _ _ => mem_top _) _ H closed
  intro J hJ ih ha u
  have hn := ih (ha.mono fun _ h => h.mono le_normalizer)
  let d (r : ℝ) := infDist ((c s)⁻¹ * c r) (J : Set G)
  have hd : LipschitzWith K d := by
    simpa only [one_mul, Function.comp_def, d] using
      (lipschitz_infDist_pt (J : Set G)).comp ((isometry_mul_left (c s)⁻¹).lipschitzWith.comp hc)
  have eq := scalar_constant hd (ha.mono fun r h => h.deriv (hn r)) s u
  have zero : d s = 0 := infDist_zero_of_mem (by simp : (c s)⁻¹ * c s ∈ J)
  exact (hJ.mem_iff_infDist_zero ⟨1,J.one_mem⟩).mpr (eq.trans zero)

end QINilpotent.PaperII
