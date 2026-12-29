module

public import QINilpotent.PaperI.ExampleLaw.Profile

/-! Pairing the cut primitive with a horizontal velocity is the limit of finite displacement pairings. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Heis
open Module Set Filter Topology
open Paths Scaling Cuts Mark MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal NNReal

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

variable {T : System μ} {P : Family T}

theorem dominated_two {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {u : ℕ → Hilbert μ} {z : Hilbert μ}
    (hu : ∀ i, ⇑(u i) =ᵐ[μ] f i) (hz : ⇑z =ᵐ[μ] g)
    (bound : ∃ C : ℝ, ∀ i ω, ‖f i ω‖ ≤ C)
    (lim : ∀ ω, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) : Tendsto u atTop (𝓝 z) := by
  obtain ⟨C,hC⟩ := bound
  have hh : Approaches μ atTop f g :=
    dominated (fun i => (Lp.aestronglyMeasurable _).congr (hu i))
      ((Lp.aestronglyMeasurable _).congr hz) ⟨C,Eventually.of_forall hC⟩
      ⟨C,fun ω => le_of_tendsto (lim ω).norm (Eventually.of_forall fun i => hC i ω)⟩ lim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine (hh.dist (p := 2) (by norm_num) (by norm_num)).congr' (Eventually.of_forall fun i => ?_)
  change _ = ‖u i-z‖
  rw [← size_two]
  apply lp_ae
  filter_upwards [hu i,hz,Lp.coeFn_sub (u i) z] with ω h₁ h₂ h₃
  rw [h₃,Pi.sub_apply,h₁,h₂]

namespace Profile
variable (A : Profile P)

theorem tends (v : V) (l : Dual ℝ Plane) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, A.velocity i v l) atTop (𝓝 (P.error v l)) := by
  refine dominated_two (fun i => A.ae_sum i v l) (P.error_ae v l) ?_ (fun ω => ?_)
  · obtain ⟨C,hC⟩ := A.bound v
    exact ⟨‖l.toContinuousLinearMap‖ * C,fun n ω => (l.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hC n ω) (norm_nonneg _))⟩
  exact (l.toContinuousLinearMap.continuous.tendsto _).comp (A.limit v ω)

noncomputable def expansion : Expansion P where
  d := A.displacement
  p := A.velocity
  diff := A.hasD
  tends := A.tends

end Profile


end QINilpotent.PaperI.Examples.Heis
