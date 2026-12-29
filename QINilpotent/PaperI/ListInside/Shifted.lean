module

public import QINilpotent.PaperI.ListInside.Uniform
public import QINilpotent.PaperI.AreaLetter.Profile

/-! The supremum over kernels in (transfer) and (trunc) can be taken
inside the mixed norm. One cancellation suffices. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure PaperII
open scoped CompactlySupported

open Estimates
open Areas (paired shifted shifted_cont)

variable {G : Type*} [Group G] [MetricSpace G]
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G} {φ : Kernel e}
variable [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [IsTopologicalGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsHaarMeasure ν] [IsProbabilityMeasure μ]
    {S : Action G (Hilbert μ)} {x : Hilbert μ} {u : ℕ → Hilbert μ}
    {f : ℕ → G → Hilbert μ} {D ρ : ℝ}
variable [IsInvInvariant ν] (hS : S.Strong) (P : Spatial S)
    (h : Shrinks σ e D ρ) (law : smoothLaw e)
    (hν : IsAddHaarMeasure (ν.map e.exp.symm))

namespace Shrinks

include hS P h law hν

theorem tested_single (mx : PolyMoments μ (x : Ω → ℝ)) :
    Tested (e := e) (Square μ) (ν.map e.exp.symm) 1
      (paired ν (shifted σ S x) (shifted_cont σ hS x)) := by
  apply OnKernels.tested _ hν (shifted_cont σ hS x)
  intro R N
  obtain ⟨_,_,r,w,⟨A⟩⟩ := h.control law hν R N
  have K := cost_mul (A.price_poly (a := A.read) (Real.sqrt_nonneg _)) (poly_norm mx)
  refine ⟨_,K,fun k hk hm => ⟨fun i => σ.kernel_moments ν hS P k i _ mx.all,
    fun n p hp ht => ?_⟩⟩
  have hz : Function.Injective (fun n : ℕ => (n : ℤ)) := Int.ofNat_injective
  have b := A.analysis hS P (hk.mono r w) hm
    ((Finset.range n).image (fun n : ℕ => (n : ℤ))) mx.all hp ht
  rw [image_field hz] at b
  exact b

theorem tested_truncated {U : Ω → ℝ}
    (m : ∀ n, HasMoments μ (u n : Ω → ℝ))
    (hU : PolyMoments μ U)
    (hu : ∀ n : ℕ, ∀ᵐ ω ∂μ, ∑ j ∈ Finset.range n, |u j ω| ≤ U ω) :
    Tested (e := e) (Square μ) (ν.map e.exp.symm) 1
      (paired ν (fun n => shifted σ S (∑ j ∈ Finset.range (n+1), u j) n)
        (fun n => shifted_cont σ hS _ n)) := by
  apply OnKernels.tested _ hν (fun n => shifted_cont σ hS _ n)
  intro R N
  obtain ⟨_,_,r,w,⟨A⟩⟩ := h.control law hν R N
  have hC := A.price_poly (a := A.write) (Real.sqrt_nonneg _)
  have K := cost_mul hC (poly_norm hU)
  refine ⟨_,K,fun k hk hm => ⟨fun i => σ.kernel_moments ν hS P k i _
    ((HasMoments.sum _ (fun j _ => m j)).congr (Lp.coeFn_fun_finsetSum _ u).symm),
    fun n p hp ht => ?_⟩⟩
  have hz : StrictMono (fun n : ℕ => (n : ℤ)) := fun _ _ ij => Int.ofNat_lt.mpr ij
  apply (A.truncated hS P (hk.mono r w) hm hz m n hp ht).trans
  apply mul_le_mul_of_nonneg_left _ (hC.nonneg _)
  apply lp_le_ae (Lp.memLp _).aestronglyMeasurable (hU.all _ ht)
  filter_upwards [hu n,Lp.coeFn_fun_finsetSum (Finset.range n) (fun j => |u j|),
    ae_all_iff.mpr (fun j => Lp.coeFn_abs (u j))] with ω ho e k
  rw [e]
  simp only [k]
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
  exact ho.trans (le_abs_self _)

theorem tested_square (m : Square μ (fun n => (u n : Ω → ℝ))) :
    Tested (e := e) (Square μ) (ν.map e.exp.symm) 1
      (paired ν (fun n => shifted σ S (u n) n) (fun n => shifted_cont σ hS _ n)) := by
  apply OnKernels.tested _ hν (fun n => shifted_cont σ hS _ n)
  intro R N
  obtain ⟨_,_,r,w,⟨A⟩⟩ := h.control law hν R N
  obtain ⟨U,hU,a⟩ := m.majorant
  have hC := A.price_poly A.mass_nonneg
  have K := cost_mul hC (poly_norm hU)
  refine ⟨_,K,fun k hk _ => ⟨fun i => σ.kernel_moments ν hS P k i _ (m.all i),
    fun n p hp ht => ?_⟩⟩
  let z := fun n : ℕ => (n : ℤ)
  have hz : Function.Injective z := Int.ofNat_injective
  have b := A.diagonal hS P (hk.mono r w) (s := (Finset.range n).image z)
    (fun i _ => extend_moments z m.all i) hp ht
  simp only [image_field hz,extend_val hz] at b
  exact b.trans (mul_le_mul_of_nonneg_left (squareNorm_bound m.all hU (a _) ht)
    (hC.nonneg _))

end Shrinks

end QINilpotent.PaperI.Transfer
