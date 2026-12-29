module

public import QINilpotent.PaperI.ListTransfer.Reindex

/-! Square estimates and synthesis along any subsequence, with constants
independent of the subsequence. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure PaperII
open scoped CompactlySupported

variable {G : Type*} [Group G] [TopologicalSpace G]
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G}
variable {D ρ R N : ℝ} {f k : C_c(G, ℝ)}

variable [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [IsTopologicalGroup G]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} [IsHaarMeasure ν]
    (hS : S.Strong) (P : Spatial S) (H : Control σ e ν R N)
variable [IsProbabilityMeasure μ] [IsInvInvariant ν] {p : ℝ≥0∞}
    [T2Space G] {a : Finset ℕ} {u : ℕ → Hilbert μ} {x : Hilbert μ}
    {z : ℕ → ℤ} {U : Ω → ℝ}

namespace Control

include P H

theorem single (hf : Regular e R N f) (hm : ∫ g, f g ∂ν = 0)
    (hz : Function.Injective z) (mx : PolyMoments μ (x : Ω → ℝ)) :
    Square μ (fun n => (σ.kernel ν hS f (z n) x : Ω → ℝ)) := by
  apply Square.of_norm (cost_mul (H.price_poly (a := H.read) (Real.sqrt_nonneg _)) (poly_norm mx))
    (fun n => σ.kernel_moments ν hS P f _ _ mx.all)
  intro n p hp ht
  have b := H.analysis hS P hf hm ((Finset.range n).image z) mx.all hp ht
  rwa [image_field hz] at b

theorem square (hf : Regular e R N f) (hz : Function.Injective z)
    (m : Square μ (fun n => (u n : Ω → ℝ))) :
    Square μ (fun n => (σ.kernel ν hS f (z n) (u n) : Ω → ℝ)) := by
  obtain ⟨U,hU,a⟩ := m.majorant
  apply Square.of_norm (cost_mul (H.price_poly H.mass_nonneg) (poly_norm hU))
    (fun n => σ.kernel_moments ν hS P f _ _ (m.all n))
  intro n p hp ht
  have b := H.diagonal hS P hf (s := (Finset.range n).image z)
    (fun i _ => extend_moments z m.all i) hp ht
  simp only [image_field hz,extend_val hz] at b
  exact b.trans (mul_le_mul_of_nonneg_left (squareNorm_bound m.all hU (a _) ht)
    ((H.price_poly H.mass_nonneg).nonneg _))

theorem synthesis_image (hf : Regular e R N f) (hm : ∫ g, f g ∂ν = 0)
    (hz : Function.Injective z) (a : Finset ℕ)
    (m : ∀ n, HasMoments μ (u n : Ω → ℝ)) (hp : 2 ≤ p) (ht : p ≠ ∞) :
    lpNorm (∑ n ∈ a, σ.kernel ν hS f (z n) (u n) : Hilbert μ) p μ ≤
      H.price H.write p * lpNorm (squareNorm a (fun n => (u n : Ω → ℝ))) p μ := by
  have b := H.synthesis hS P hf hm (s := a.image z)
    (fun i _ => extend_moments z m i) hp ht
  simpa only [Finset.sum_image hz.injOn,image_field hz,extend_val hz] using b

theorem truncated (hf : Regular e R N f) (hm : ∫ g, f g ∂ν = 0) (hz : StrictMono z)
    (m : ∀ n, HasMoments μ (u n : Ω → ℝ)) (N : ℕ) (hp : 2 ≤ p) (ht : p ≠ ∞) :
    lpNorm (squareNorm (Finset.range N)
      (fun n => (σ.kernel ν hS f (z n) (∑ j ∈ Finset.range (n+1), u j) : Ω → ℝ))) p μ ≤
      H.price H.write p * lpNorm (∑ j ∈ Finset.range N, |u j| : Hilbert μ) p μ := by
  have b := H.truncate hS P hf hm (s := (Finset.range N).image z)
    (fun i _ => extend_moments z m i) hp ht
  simp only [image_field hz.injective,Finset.sum_image hz.injective.injOn,extend_val hz.injective] at b
  apply le_trans _ b
  apply le_of_eq
  congr 1
  ext ω
  simp only [squareNorm]
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [image_prefix hz (Finset.mem_range.mp hn)]

theorem square_truncated (hf : Regular e R N f) (hm : ∫ g, f g ∂ν = 0)
    (hz : StrictMono z) (m : ∀ n, HasMoments μ (u n : Ω → ℝ))
    (hU : PolyMoments μ U)
    (hu : ∀ n : ℕ, ∀ᵐ ω ∂μ, ∑ j ∈ Finset.range n, |u j ω| ≤ U ω) :
    Square μ (fun n => (σ.kernel ν hS f (z n) (∑ j ∈ Finset.range (n+1), u j) : Ω → ℝ)) := by
  have hK := H.price_poly (a := H.write) (Real.sqrt_nonneg _)
  apply Square.of_norm (cost_mul hK (poly_norm hU))
    (fun n => σ.kernel_moments ν hS P f _ _ ((HasMoments.sum _ (fun i _ => m i)).congr (Lp.coeFn_fun_finsetSum _ u).symm))
  intro n p hp ht
  apply (H.truncated hS P hf hm hz m n hp ht).trans
  apply mul_le_mul_of_nonneg_left _ (hK.nonneg _)
  apply lp_le_ae (Lp.memLp _).aestronglyMeasurable (hU.all _ ht)
  filter_upwards [hu n,Lp.coeFn_fun_finsetSum (Finset.range n) (fun j => |u j|),
    ae_all_iff.mpr (fun j => Lp.coeFn_abs (u j))] with ω ho e k
  rw [e]
  simp only [k]
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
  exact ho.trans (le_abs_self _)

end Control

end QINilpotent.PaperI.Transfer
