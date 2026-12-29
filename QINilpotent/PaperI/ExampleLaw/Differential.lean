module

public import QINilpotent.PaperI.ExampleLaw.Signals

/-! A bounded classical derivative along the sample action gives the corresponding strong Hilbert derivative. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Heis
open Module Set Filter Topology
open Paths Scaling Cuts Mark MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal NNReal

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

namespace System
variable (T : System μ) {f g : Ω → ℝ} {a : V}

theorem translate {u : Hilbert μ} (h : ⇑u =ᵐ[μ] f) (x : H) :
    ⇑(T.S.T x u) =ᵐ[μ] (fun ω => f (T.shift x ω)) :=
  (T.acts x u).trans ((T.mp x).quasiMeasurePreserving.ae_eq_comp h)

def Along (a : V) (f g : Ω → ℝ) :=
  ∀ ω, HasDerivAt (fun t : ℝ => f (T.shift (e.exp (t • a)) ω)) (g ω) 0

variable {T}

theorem Along.line (h : T.Along a f g) (ω : Ω) (s : ℝ) :
    HasDerivAt (fun t : ℝ => f (T.shift (e.exp (t • a)) ω))
      (g (T.shift (e.exp (s • a)) ω)) s := by
  have hh := h (T.shift (e.exp (s • a)) ω)
  rw [hasDerivAt_iff_tendsto_slope_zero] at hh ⊢
  simpa only [zero_add,zero_smul,e.zero,e.line,T.mul,T.one] using hh

theorem Along.bound (h : T.Along a f g) (k : Signal g) :
    ∃ B : ℝ, ∀ᶠ t : ℝ in 𝓝[≠] 0,
      ∀ ω, ‖t⁻¹ • (f (T.shift (e.exp (t • a)) ω)-f ω)‖ ≤ B := by
  obtain ⟨B,hB⟩ := k.bounded
  refine ⟨B.toNNReal,?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  intro ω
  have hh := lipschitzWith_of_nnNorm_deriv_le (C := B.toNNReal)
    (fun s => (h.line ω s).differentiableAt) (fun s => by
      rw [(h.line ω s).deriv]
      exact (hB _).trans (Real.le_coe_toNNReal _))
  have hd := hh.dist_le_mul t 0
  rw [norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr ht),mul_comm]
  simpa only [dist_eq_norm,zero_smul,e.zero,T.one,sub_zero] using hd

theorem Along.hasD (h : T.Along a f g) (hf : Signal f) (hg : Signal g) :
    T.S.HasD e a (scalar μ f) (scalar μ g) := by
  let w (t : ℝ) (ω : Ω) := f (T.shift (e.exp (t • a)) ω)
  have r : Rate μ w f g := by
    refine ⟨?_,hf.all _,dominated (fun t => ?_) hg.measurable.aestronglyMeasurable
      (h.bound hg) hg.bounded (fun ω => ?_)⟩
    · simp [w,e.zero,T.one]
    · exact (((hf.measurable.comp (T.mp _).measurable).sub hf.measurable).const_smul
        t⁻¹).aestronglyMeasurable
    · simpa only [zero_add,zero_smul,e.zero,T.one,w] using (h ω).tendsto_slope_zero
  exact r.origin (fun t => T.translate (hf.rep _) _) (hg.rep _)

end System


end QINilpotent.PaperI.Examples.Heis
