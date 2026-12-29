module

public import QINilpotent.PaperI.ListKernel.Modulus

/-! Locality in the Hilbert lattice. The null set for each group element
may depend on that element. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure
open scoped CompactlySupported

variable {Ω G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [IsFiniteMeasureOnCompacts ν]
    {S : Action G (Hilbert μ)} {x y : Hilbert μ} {f k : C_c(G, ℝ)}

variable (P : Spatial S)
include P

omit [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem shift_event {B L : Set Ω} (hL : NullMeasurableSet L μ) (hB : NullMeasurableSet B μ)
    {g : G} (h : ∀ᵐ ω ∂μ, ω ∈ L → P.shift g ω ∈ B) (x : Hilbert μ) :
    onEvent hL (S.T g x) = onEvent hL (S.T g (onEvent hB x)) := by
  apply Lp.ext
  filter_upwards [h,event_ae hL (S.T g x),event_ae hL (S.T g (onEvent hB x)),
    P.apply g x,P.apply g (onEvent hB x),(P.mp g).quasiMeasurePreserving.ae
      (event_ae hB x)] with ω hw a b u v c
  rw [a,b]
  by_cases e : ω ∈ L
  · rw [indicator_of_mem e,indicator_of_mem e,u,v,Function.comp_apply,Function.comp_apply,c,
      indicator_of_mem (hw e)]
  · rw [indicator_of_notMem e,indicator_of_notMem e]

theorem convolve_restrict (ν : Measure G) [IsFiniteMeasureOnCompacts ν] (hS : S.Strong)
    {K : Set G} (out : ∀ g ∉ K, f g = 0)
    {B L : Set Ω} (hL : NullMeasurableSet L μ) (hB : NullMeasurableSet B μ)
    (h : ∀ g ∈ K, ∀ᵐ ω ∂μ, ω ∈ L → P.shift g ω ∈ B) (x : Hilbert μ) :
    ∀ᵐ ω ∂μ, ω ∈ L → convolve ν hS f x ω = convolve ν hS f (onEvent hB x) ω := by
  have eq : onEvent hL (convolve ν hS f x) = onEvent hL (convolve ν hS f (onEvent hB x)) := by
    rw [convolve_apply,convolve_apply,← (onEvent hL).integral_comp_comm (weighted_int ν hS f x),
      ← (onEvent hL).integral_comp_comm (weighted_int ν hS f _)]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    simp only [map_smul]
    by_cases hg : g ∈ K
    · rw [shift_event P hL hB (h _ hg)]
    · rw [out g hg,zero_smul,zero_smul]
  filter_upwards [event_ae hL (convolve ν hS f x),
    event_ae hL (convolve ν hS f (onEvent hB x))] with ω a b hw
  rw [eq,b,indicator_of_mem hw,indicator_of_mem hw] at a
  exact a.symm

end QINilpotent.PaperI.Transfer
