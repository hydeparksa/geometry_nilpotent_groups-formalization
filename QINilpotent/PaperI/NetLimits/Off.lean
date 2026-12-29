module

public import QINilpotent.PaperI.NetLimits.Along

/-! Vanishing of the component outside the leaf along every fixed free input. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
variable {Y B Z : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (j : V →ₗ[ℝ] Y) (π : Y →ₗ[ℝ] V)
    (q₂ : L →ₗ[ℝ] B) (q₃ : L →ₗ[ℝ] Z)
variable [IsIsometricSMul G G]
variable {I : Type*} {l : Filter I} {r : I → ℝ} {k : I → ℕ} {κ ε : ℝ}
variable {p : I → G → Y} {K : ℝ≥0}
variable {H j π q₂ q₃} (h : AtScales H j π q₂ q₃ l r k κ ε p)

include h in
omit [IsIsometricSMul G G] in
theorem AtScales.off (x : G) :
    Tendsto (fun s => (r s)⁻¹ • p s (D.δ (r s) x) -
      j (normalFirst D (r s)⁻¹ (π ∘ p s) x)) l (𝓝 0) := by
  obtain ⟨w,rfl⟩ := words_onto H x
  let z s := offRead j π L (samplePath H π (p s) (w.map (fun v => r s • v)))
  have hz : ∀ᶠ s in l, ‖z s‖ ≤ (r s)^(((1:ℕ):ℝ)-ε) := by
    filter_upwards [h.tests,h.fits w] with s ht hw
    simpa only [Nat.cast_one] using ht.off _ hw
  apply (shrink_test h.large h.gain 1 hz).congr'
  filter_upwards [h.large.eventually (eventually_gt_atTop (0:ℝ))] with s hs
  simp only [pow_one,z,offRead,samplePath,LinearMap.comp_apply,LinearMap.fst_apply,
    LinearMap.sub_apply,LinearMap.id_apply,word_scale H hs,smul_sub,normalFirst,
    inv_inv,Function.comp_apply,map_smul]

end QINilpotent.PaperI.Geometry
