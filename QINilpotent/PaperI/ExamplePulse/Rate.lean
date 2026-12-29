module

public import QINilpotent.PaperI.ExamplePulse.Phase

/-! Velocity of a periodic packet along any left-framed curve. The matrix response is precisely the horizontal derivative after dilation. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Pulse
open Module Set Filter Topology
open Heis Contact Real Metric MeasureTheory Paths Heis.Turn
open Contact.Waves (A smoothA)
open scoped NNReal ENNReal

variable {γ : ℝ → H} {s : ℝ} {v : V}

theorem derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Plane → E}
    (h : Strip f) (speed : Speed e γ s v) :
    HasDerivAt (fun t => f (phase (γ t))) (fderiv ℝ f (phase (γ s)) (D.ray 1 (phase (γ s)) v)) s := by
  let k := (⌊(γ s).y⌋ : ℝ)
  let F (g : H) := (2*π*(g.z + k*g.x),g.y-k)
  have he : (fun t => f (phase (γ t))) =ᶠ[𝓝 s] fun t => f (F (γ t)) :=
    (near h.flat (γ s)).comp_tendsto (H.chart.symm.continuous.continuousAt.tendsto.comp
      (speed_coord.mp speed).continuousAt.tendsto)
  apply HasDerivAt.congr_of_eventuallyEq _ he
  have hh : HasDerivAt (fun t => F (γ t)) (D.ray 1 (phase (γ s)) v) s := by
    obtain ⟨x,y,z⟩ := speed_iff.mp speed
    convert ((z.add (x.const_mul k)).const_mul (2*π)).prodMk (y.sub_const k) using 1
    ext <;> simp [Recipe.ray_apply,Recipe.b,D,phase,Int.fract,k,-Int.self_sub_floor]
    ring
  exact ((h.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hh)

theorem scaled {t r : ℝ} (ht : |t| < D.δ) (hr : 0 < r) (speed : Speed e γ s v) :
    HasDerivAt (fun x => r • D.field t (phase (scale r⁻¹ (γ x))))
      (D.response t r⁻¹ (phase (scale r⁻¹ (γ s))) v).1 s := by
  have hd := (derivative (D.packet.slice ht) (scale_speed speed r⁻¹)).const_smul r
  have he (p : Plane) : D.ray 1 p (δ r⁻¹ v) = r⁻¹ • D.ray r⁻¹ p v := by
    ext <;> simp [Recipe.ray_apply,δ]
    ring
  rw [he,map_smul,smul_smul,mul_inv_cancel₀ hr.ne',one_smul] at hd
  exact hd

theorem coordinates {t z : ℝ} (ht : |t| < D.δ) (v : V) :
    Continuous (fun s => (D.response t z (angle s) v).1) := by
  have h := (evaluation ((D.response_packet z).slice ht)).1
  exact (h.clm_apply continuous_const).fst

end QINilpotent.PaperI.Examples.Pulse
