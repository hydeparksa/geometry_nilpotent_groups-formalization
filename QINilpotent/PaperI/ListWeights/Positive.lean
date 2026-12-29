module

public import QINilpotent.PaperI.ListWeights.Band

/-! The enlarged averages satisfy the composition inequality and hence
the maximal estimate at any shift of the scale. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure PaperII
open scoped CompactlySupported ContDiff

variable {G : Type*} [Group G] [TopologicalSpace G]
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G}
variable {D ρ R N : ℝ} {f k : C_c(G, ℝ)}

variable [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [IsTopologicalGroup G]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} [IsHaarMeasure ν]
    (hS : S.Strong) (P : Spatial S) (H : Control σ e ν R N)

namespace Control

include P H

theorem twice {i j : ℤ} (ij : i ≤ j) {x : Hilbert μ} (hx : 0 ≤ x) :
    σ.kernel ν hS H.k i (σ.kernel ν hS H.k j x) ≤ H.C • σ.kernel ν hS H.k (j+H.d) x := by
  let z := H.C • σ.kernel ν hS H.k (j+H.d) x
  have int : Integrable (fun g => H.k g • z) ν := (weight_int ν H.k).smul_const z
  apply le_trans (integral_mono (σ.kernel_int ν hS H.k i _) int ?_)
  · rw [integral_smul_const,H.bubble.unit,one_smul]
  intro g
  by_cases hg : g ∈ disc e R
  · have b := H.translate hS P H.regular ij hg x
    rw [abs_of_nonneg hx] at b
    exact smul_le_smul_of_nonneg_left ((le_abs_self _).trans b) (H.bubble.nonneg g)
  simp only [H.regular.outside _ hg,zero_smul,le_refl]

theorem positive [IsProbabilityMeasure μ] [IsInvInvariant ν] :
    Positive (σ.kernel ν hS H.k) 1 H.C H.d where
  positive := zero_le_one
  enlarge := H.dom.bounded
  bound := fun i x => by
    simpa only [H.bubble.mass] using σ.kernel_norm ν hS H.k i x
  pos := fun i _ hx => convolve_pos ν (σ.strong hS i) (σ.spatial P i) H.bubble.nonneg hx
  adj := fun i x y => by rw [σ.kernel_adjoint,H.bubble.symmetric]
  twice := fun ij _ hx => H.twice hS P ij hx
  mass := fun i c => by
    rw [DyadicLaw.kernel,convolve_const _ _ (σ.spatial P i),H.bubble.unit]
  moments := σ.kernel_moments ν hS P H.k

end Control

theorem Positive.shift [IsProbabilityMeasure μ]
    {A : ℤ → Hilbert μ →L[ℝ] Hilbert μ} {M C : ℝ} {d : ℤ}
    (h : Positive A M C d) (k : ℤ) : Positive (fun i => A (i+k)) M C d where
  positive := h.positive
  enlarge := h.enlarge
  bound i := h.bound _
  pos i := h.pos _
  adj i := h.adj _
  twice := fun {i j} ij _ hx => by
    rw [add_right_comm j d k]
    exact h.twice (add_le_add_left ij k) hx
  mass i := h.mass _
  moments i := h.moments _

namespace Control

include P H

theorem variation (hf : Regular e R N f) {i j : ℤ} (ij : i ≤ j) {g : G}
    (hg : g ∈ disc e R) (x : Hilbert μ) :
    ‖S.T (σ.act i g) (σ.kernel ν hS f j x) - σ.kernel ν hS f j x‖ ≤
      H.W * decay H.ρ i j * ‖x‖ := by
  have b := H.change hS P hf ij (disc_inv hg) x
  rw [map_inv (σ.act i),inv_inv] at b
  have t := norm_mono (abs_nonneg _) b
  have c := mul_nonneg H.dom.variation (decay_nonneg H.shrinks.ratio i j)
  rw [norm_abs_eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg c] at t
  apply t.trans
  apply mul_le_mul_of_nonneg_left _ c
  simpa only [H.bubble.mass,one_mul,norm_abs_eq] using σ.kernel_norm ν hS H.k (j+H.d) |x|

end Control

end QINilpotent.PaperI.Transfer
