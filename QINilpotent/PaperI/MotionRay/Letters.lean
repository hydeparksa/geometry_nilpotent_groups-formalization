module

public import QINilpotent.PaperI.MotionRay.Scale

/-! The long and short flows give letters satisfying all the bounds required by the doubling argument. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G U : Type*} [Group G] [AddCommGroup U] [Module ℝ U]
    {S : Action G (Hilbert μ)} {T : Spatial S} {D : Subgroup G} {B : U →ₗ[ℝ] Dual ℝ U}
namespace Motion
variable (m : Motion T D B) {g j k : ℝ → G}
    (hg : ∀ r, g r ∈ D) (hj : ∀ r, j r ∈ D) (hk : ∀ r, k r ∈ D)
variable (w : TwoScales B)
variable {m w} {L : Type*} [TopologicalSpace G] [NormedAddCommGroup L]
    [NormedSpace ℝ L] {e : ExpChart G L} {X Y : L} {a b : ℝ} {v : U}
namespace Along
variable (u : m.Along e X v) [FiniteDimensional ℝ U]
include u

theorem long (hv : v ∈ w.A) (h : ModCost μ w.a w.M (fun t => m.f (e.exp (t • X)))) :
    m.Letter w (fun r : ℝ => e.exp (r^((1:ℝ)) • X)) := by
  simp only [Real.rpow_one]
  have hz : ∀ x ∈ w.M, ∀ y ∈ w.M, B x y = 0 := fun _ hx _ hy => w.on_N _ hx _ (w.le hy)
  have he : 1 + w.a < w.height := by unfold TwoScales.height; linarith [w.gap]
  have hk := u.displacement hv w.on_A hz h w.pos (w.gap.trans w.short).le
  have hc := u.diagonal hv w.on_A h
  refine ⟨⟨u.mem,u.mark_cost,?_,u.first_cost,h.raise w.gap.le,h.mono w.le⟩,
    hk.below (m.lower_ae _) he,hc.below (m.mixed_ae _ _) he⟩
  apply ModCost.within
  intro t _
  rw [u.mark]
  exact w.A.smul_mem t hv

theorem short (h : ModCost μ w.a w.N (fun t => m.f (e.exp (t • X)))) :
    m.Letter w (fun r : ℝ => e.exp (r^w.b • X)) := by
  have hb := w.positive.le
  have hf := (u.first_cost.reparametrise hb).raise (mul_one w.b).le
  have hm := (u.mark_cost.reparametrise hb).raise (mul_one w.b).le
  have hl := (h.reparametrise hb).raise (mul_le_of_le_one_left w.pos.le w.short.le)
  obtain ⟨hk,hc⟩ := u.quadratic
  have he : w.b * 2 < w.height := by unfold TwoScales.height; linarith [w.short]
  exact ⟨⟨fun _ => u.mem _,hm.raise w.short.le,hm.mono bot_le,hf.raise w.short.le,
      hf.mono bot_le,hl⟩,
    (hk.reparametrise hb).below (m.lower_ae _) he,
    (hc.reparametrise hb).below (m.mixed_ae _ _) he⟩

end Along
end Motion

end QINilpotent.PaperI.Scaling
