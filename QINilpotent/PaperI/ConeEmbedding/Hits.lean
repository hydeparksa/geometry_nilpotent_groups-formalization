module

public import QINilpotent.PaperI.ConeEmbedding.Degree

/-! A test in a neighbourhood missed by the image would contradict the non-zero degree. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology MeasureTheory Measure Metric PaperII.Degree PaperII.Weak
open scoped NNReal ContDiff Pointwise

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    {D : Dilations G} {x : G} {A F : G → G} {K J : ℝ≥0}
    (hf : LipschitzWith K F) (hi : AntilipschitzWith J F)
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [SecondCountableTopology G]

include hf hi H μ

theorem hits_one : 1 ∈ range F := by
  let _ := proper D
  by_contra hn
  have hc := hi.isClosed_range hf.uniformContinuous
  obtain ⟨φ,hφ⟩ := Mollifier.small e μ (hc.isOpen_compl.mem_nhds hn)
  have he : signedIntegral μ e D F φ.test = 0 := by
    have hz (x : G) : φ.test.val (F x) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hφ h (mem_range_self x))
    simp [signedIntegral,hz]
  obtain ⟨x,A,h,ha⟩ := (H.ae_pansu μ hf.locallyLipschitz).exists
  obtain ⟨_,lip⟩ := h.tangent.exists_lip hf.locallyLipschitz
  have bij := tangent_bijective hi e h ha
  have hd := degree_linear H μ lip bij φ.test
  have ne := det_ne e ha bij
  rw [signed_embedding hf hi H μ h] at he
  rw [he,φ.mass,mul_one] at hd
  exact div_ne_zero ne (abs_ne_zero.mpr ne) hd.symm

theorem onto : Function.Surjective F := by
  intro y
  let B (x : G) := y⁻¹ * F x
  have b : LipschitzWith K B := LipschitzWith.of_dist_le_mul fun x z => by
    rw [show B x = y⁻¹ * F x from rfl,show B z = y⁻¹ * F z from rfl,dist_mul_left]
    exact hf.dist_le_mul x z
  have j : AntilipschitzWith J B := AntilipschitzWith.of_le_mul_dist fun x z => by
    rw [show B x = y⁻¹ * F x from rfl,show B z = y⁻¹ * F z from rfl,dist_mul_left]
    exact hi.le_mul_dist x z
  obtain ⟨x,hx⟩ := hits_one b j H μ
  exact ⟨x,(inv_mul_eq_one.mp hx).symm⟩

end QINilpotent.PaperI.Geometry
