module

public import QINilpotent.PaperI.ThresholdStrips.Joint
public import QINilpotent.PaperI.ThresholdStrips.Strong

/-! The induced real Koopman representation is strongly continuous, with fixed space the constants. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure Filter Topology PaperII PaperII.Weak


namespace Threshold.Strips
open Cuts Mark Examples.Heis
open scoped ENNReal NNReal

namespace Stack
variable {R : ℕ → ℝ} (P : Stack R)

noncomputable def S : Action H (Hilbert P.measure) where
  T := {
    toFun g := (Lp.compMeasurePreservingₗᵢ ℝ (P.shift g) (P.mp g)).toContinuousLinearMap
    map_one' := by
      apply ContinuousLinearMap.ext
      intro u
      change Lp.compMeasurePreserving (P.shift 1) (P.mp 1) u = u
      apply Lp.ext
      exact (Lp.coeFn_compMeasurePreserving u (P.mp 1)).trans
        (show u ∘ P.shift 1 =ᵐ[P.measure] u by simp only [Function.comp_def,P.one]; exact ae_eq_refl _)
    map_mul' g h := by
      apply ContinuousLinearMap.ext
      intro u
      change Lp.compMeasurePreserving (P.shift (g*h)) (P.mp _) u =
        Lp.compMeasurePreserving (P.shift g) (P.mp g) (Lp.compMeasurePreserving (P.shift h) (P.mp h) u)
      rw [← Lp.compMeasurePreserving_comp_apply]
      have he : P.shift (g*h) = P.shift h ∘ P.shift g := funext (P.mul g h)
      congr 2
  }
  iso g u v := (Lp.compMeasurePreservingₗᵢ ℝ (P.shift g) (P.mp g)).inner_map_map u v

theorem acts (g : H) (u : Hilbert P.measure) :
    ⇑(P.S.T g u) =ᵐ[P.measure] u ∘ P.shift g := Lp.coeFn_compMeasurePreserving _ _

theorem stationary : Stationary P.S where
  fixed g := by
    refine Lp.ext ((P.acts g _).trans ?_)
    have hc := Lp.coeFn_const 2 P.measure (1:ℝ)
    exact ((P.mp g).quasiMeasurePreserving.ae_eq_comp hc).trans hc.symm
  ergodic u hu := by
    obtain ⟨c,hc⟩ := P.invariant (Lp.stronglyMeasurable u).measurable (fun g => by
      have hh := P.acts g u
      rw [(Space.mem_fixed _ _).mp hu _ (Subgroup.mem_top g)] at hh
      exact hh.symm) (Lp.memLp u)
    refine ⟨c,Lp.ext ?_⟩
    filter_upwards [hc,Lp.coeFn_smul c (ones P.measure),
      Lp.coeFn_const 2 P.measure (1:ℝ)] with p eq hs ho
    change ones P.measure p = 1 at ho
    rw [eq,hs,Pi.smul_apply,ho,smul_eq_mul,mul_one]

theorem strong : P.S.Strong := by
  let _ : P.measure.WeaklyRegular :=
    WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure _
  apply Strips.strong P.mp P.acts
  intro h
  filter_upwards [(P.mp h).quasiMeasurePreserving.ae P.cont] with p hp
  have he : ContinuousAt (fun g => P.shift g (P.shift h p)) (h⁻¹*h) := by
    rw [inv_mul_cancel]
    exact hp
  have hc := he.comp (continuousAt_const (y := h⁻¹) |>.mul (continuousAt_id (x := h)))
  simpa only [Function.comp_def,← P.mul,mul_inv_cancel_left] using hc

end Stack

end Threshold.Strips

end QINilpotent.PaperI
