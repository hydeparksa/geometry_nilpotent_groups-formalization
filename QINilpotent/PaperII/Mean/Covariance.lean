module

public import QINilpotent.PaperII.Mean.Mollifier
public import QINilpotent.PaperII.Shared.Blowup

/-! Regularisation with a moving left centre. The normalised input
is rescaled with a fixed base point, including when the smoothed map
is later differentiated in position and scale. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak
open scoped ContDiff
namespace Mollifier

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    (φ : Mollifier e μ) (H : Stratified e D i c) {F : G → G} {r s : ℝ}

noncomputable def mean (F : G → G) (r : ℝ) (x : G) : G :=
  H.central.centre μ φ.test.val (fun y => F (x * D.δ r y))

theorem mean_iff (hf : Continuous F) (hr : 0 < r) (x z : G) :
    φ.mean H F r x = z ↔
      (∫ y, φ.test.val y • e.exp.symm (z⁻¹ * F (x * D.δ r y)) ∂μ) = 0 :=
  H.central.centre_iff μ (test_cont φ.test) (test_compact φ.test) φ.mass
    (hf.comp (continuous_const.mul (D.continuous hr))) z

theorem mean_left (hf : Continuous F) (hr : 0 < r) (a x : G) :
    φ.mean H (fun y => a * F y) r x = a * φ.mean H F r x :=
  H.central.centre_left μ (test_cont φ.test) (test_compact φ.test) φ.mass
    (hf.comp (continuous_const.mul (D.continuous hr))) a

omit [FiniteDimensional ℝ L] [BorelSpace G] [IsHaarMeasure μ] in
theorem mean_translate (F : G → G) (r : ℝ) (a x : G) :
    φ.mean H (fun y => F (a * y)) r x = φ.mean H F r (a*x) := by
  simp only [mean,mul_assoc]

theorem mean_hom (A : G →* G) (ha : Continuous A) (hr : 0 < r) (x : G) :
    φ.mean H A r x = A x := by
  let B := A.comp (D.δ r).toMonoidHom
  have hb : Continuous B := ha.comp (D.continuous hr)
  have eq := H.central.centre_map μ (test_cont φ.test) (test_compact φ.test) φ.mass
    continuous_id H.central B hb
  rw [φ.centre_id H,map_one] at eq
  have left := H.central.centre_left μ (test_cont φ.test) (test_compact φ.test) φ.mass
    (hb.comp (continuous_id (X := G))) (A x)
  rw [eq,mul_one] at left
  simp only [mean,map_mul]
  exact left

theorem mean_rescale (hf : Continuous F) (g x : G) (hr : 0 < r) (hs : 0 < s) :
    φ.mean H (PaperII.rescale D F g r) s x =
      (D.δ r).symm ((F g)⁻¹ * φ.mean H F (r*s) (g * D.δ r x)) := by
  let f y := F (g * D.δ r x * D.δ (r*s) y)
  have cf : Continuous f := hf.comp (continuous_const.mul (D.continuous (mul_pos hr hs)))
  let A := (D.δ r).symm.toMonoidHom
  have ca : Continuous A := D.symm_continuous hr
  have eq := H.central.centre_map μ (test_cont φ.test) (test_compact φ.test) φ.mass
    (show Continuous (fun y => (F g)⁻¹ * f y) from continuous_const.mul cf) H.central A ca
  rw [H.central.centre_left μ (test_cont φ.test) (test_compact φ.test) φ.mass cf] at eq
  simp only [mean,PaperII.rescale,map_mul (D.δ r),H.generates.multiply hr hs,mul_assoc]
  simpa only [f,mul_assoc] using! eq

end Mollifier
end QINilpotent.PaperII
