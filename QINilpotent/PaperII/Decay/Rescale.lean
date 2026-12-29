module

public import QINilpotent.PaperII.Decay.Oscillation

/-! Pass from oscillation to normalised energy decay. The factor
from Haar measure cancels before the energy threshold is chosen. -/
@[expose] public section
namespace QINilpotent.PaperII.Decay
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Cartan Variation
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {B : G ≃ G} {K J : ℝ≥0}
    {r s : ℝ}

open Energy

variable {M : Subgroup (V ≃ₗ[ℝ] V)}

theorem energy_zoom (B : G ≃ G) (hr : 0 < r) (s : ℝ) :
    energy H μ (zoom D B r) s = scaleFactor D μ hr * energy H μ B (r*s) := by
  simpa only [energy,gradient_zoom H _ hr,sample,one_mul] using
    sample_eq D μ hr (fun x => ‖Energy.gradient H B x‖^2) s 1

theorem interior_decay (hs : H.tensor.first = ⊥) (hc : Caccioppoli H μ M K J) :
    ∃ U C : ℝ, 2 ≤ U ∧ 0 ≤ C ∧ ∀ θ : ℝ, 0 < θ → 3*θ ≤ 2 →
      ∃ δ > 0, ∀ B : G ≃ G, Admissible μ H.horizontal M K J B → energy H μ B U < δ →
        energy H μ (zoom D B θ) 1 ≤ C * energy H μ B U := by
  obtain ⟨A,ha,a⟩ := hc
  obtain ⟨U,C,hu,hc,d⟩ := oscillation_decay H μ hs K
  have v := volume_pos D μ (by norm_num : (0 : ℝ) < 2)
  refine ⟨U,A * C * μ.real (ball (1 : G) 2),hu,by positivity,fun θ hθ ht => ?_⟩
  obtain ⟨δ,hd,h⟩ := d θ hθ ht
  refine ⟨δ,hd,fun B hf eB => ?_⟩
  obtain ⟨b,bd⟩ := h B hf.lip eB
  have f : Admissible μ H.horizontal M K J (localMap H B θ b 1) :=
    (hf.move _ _).dilate hθ
  have bound := a _ f 0
  rw [local_energy H μ B hθ,local_oscillation H μ B hθ,sample_eq D μ hθ
    (fun x => ‖H.offset B x - b‖^2),mul_comm θ 2] at bound
  have eq : energy H μ (zoom D B θ) 1 =
      sample D μ (fun x => ‖Energy.gradient H B x‖^2) θ 1 1 := by
    simp only [energy,gradient_zoom H _ hθ,sample,one_mul]
  have vθ := sample_eq D μ hθ (fun _ => 1) 2 1
  simp only [sample,setIntegral_const,smul_eq_mul,mul_one,mul_comm θ (2 : ℝ)] at vθ
  rw [eq,vθ]
  refine bound.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left bd (scaleFactor_pos D μ hθ).le) (sq_nonneg θ⁻¹)) ha).trans_eq ?_)
  field_simp

theorem red_decay (hs : H.tensor.first = ⊥) (hc : Caccioppoli H μ M K J) :
    SmallEnergy H μ M K J := by
  obtain ⟨U,C,hu,hc,d⟩ := interior_decay H μ hs hc
  have up : 0 < U := by linarith
  have hi := inv_pos.mpr up
  have p := scaleFactor_pos D μ hi
  refine ⟨C * scaleFactor D μ hi,mul_nonneg hc p.le,?_⟩
  have t : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 < θ := self_mem_nhdsWithin
  have cont : Continuous (fun x : ℝ => 3 * (U * x)) := by fun_prop
  have s : ∀ᶠ θ in 𝓝 (0 : ℝ), 3 * (U*θ) < 2 :=
    cont.continuousAt.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [t,eventually_nhdsWithin_of_eventually_nhds s] with θ hθ small
  have ht := mul_pos up hθ
  obtain ⟨δ,hd,h⟩ := d (U*θ) ht small.le
  refine ⟨δ / scaleFactor D μ hi,by positivity,fun B hf eB => ?_⟩
  have eq := energy_zoom H μ B hi U
  rw [inv_mul_cancel₀ up.ne'] at eq
  have e : energy H μ (zoom D B U⁻¹) U < δ := by
    rw [eq,mul_comm]
    exact (lt_div_iff₀ p).mp eB
  have z := h _ (hf.dilate hi) e
  rwa [zoom_zoom H B hi ht,inv_mul_cancel_left₀ up.ne',eq,← mul_assoc] at z

end QINilpotent.PaperII.Decay
