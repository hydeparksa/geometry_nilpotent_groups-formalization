module

public import QINilpotent.PaperI.PolynomialMoments.Holder

/-! Fixed-field estimates and the arithmetic of polynomial moment bounds. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {f g : Ω → E} {h : Ω → F} {p : ℝ≥0∞}

structure PolyMoments (μ : Measure Ω) (f : Ω → E) : Prop where
  all : HasMoments μ f
  cost : PolynomialCost (fun p => lpNorm f p μ)

namespace PolyMoments

theorem congr (a : PolyMoments μ f) (eq : f =ᵐ[μ] g) : PolyMoments μ g :=
  ⟨a.all.congr eq,a.cost.mono fun _ _ _ => (lp_ae _ eq).ge⟩

theorem shift (a : PolyMoments μ f) {σ : Ω → Ω} (hs : MeasurePreserving σ μ μ) :
    PolyMoments μ (fun ω => f (σ ω)) :=
  ⟨a.all.shift hs,a.cost.mono fun _ _ _ => (lp_shift _ a.all hs).le⟩

theorem add (a : PolyMoments μ f) (b : PolyMoments μ g) :
    PolyMoments μ (fun ω => f ω + g ω) :=
  ⟨a.all.add b.all,(a.cost.add b.cost).mono fun p hp ht =>
    lpNorm_add_le (a.all p ht) (le_trans (by norm_num) hp)⟩

theorem sub (a : PolyMoments μ f) (b : PolyMoments μ g) :
    PolyMoments μ (fun ω => f ω - g ω) :=
  ⟨a.all.sub b.all,(a.cost.add b.cost).mono fun p hp ht =>
    lpNorm_sub_le (a.all p ht) (le_trans (by norm_num) hp)⟩

variable [IsProbabilityMeasure μ]

theorem of_bound (hf : AEStronglyMeasurable f μ) (C : ℝ) (h : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ C) :
    PolyMoments μ f := by
  refine ⟨fun _ _ => MemLp.of_bound hf C h,
    (PolynomialCost.const |C|).mono (fun p _ _ => ?_)⟩
  have hh := eLpNorm_le_of_ae_bound (p := p) hf h
  rw [measure_univ,ENNReal.one_rpow,one_mul] at hh
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  rw [toReal_eLpNorm,ENNReal.toReal_ofReal'] at ht
  exact ht.trans (max_le (le_abs_self _) (abs_nonneg _))

theorem const (x : E) : PolyMoments μ (fun _ => x) :=
  of_bound aestronglyMeasurable_const ‖x‖ (Eventually.of_forall fun _ => le_rfl)

end PolyMoments

end QINilpotent.PaperI.Scaling
