module

public import QINilpotent.PaperI.ListTransfer.Finite
public import QINilpotent.PaperI.ListSquare.Envelope

/-! The maximal inequality. The common majorant works for all integer
scales and for all kernels in the fixed bounded family. -/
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
    {s : Finset ℤ} {u : ℤ → Hilbert μ} {x : Hilbert μ}

namespace Control

include P H

theorem maximum (s : Finset ℤ) (mx : HasMoments μ (x : Ω → ℝ)) (hp : 2 ≤ p) (ht : p ≠ ∞) :
    lpNorm (peakField s (fun i => σ.kernel ν hS H.k (i+H.d) |x|)) p μ ≤
      maxCost 1 H.C p * lpNorm x p μ := by
  have a := (H.positive hS P).shift H.d
  have b := a.toAverages.maximum a.mass s (moments_abs mx)
    (fun i _ => a.moments i _ (moments_abs mx)) hp ht
  rwa [lp_ae _ (Lp.coeFn_abs x),show lpNorm (fun ω => |x ω|) p μ =
    lpNorm x p μ from lpNorm_abs mx.meas _] at b

theorem majorant (mx : PolyMoments μ (x : Ω → ℝ)) :
    ∃ U, PolyMoments μ U ∧ ∀ {f}, Regular e R N f → ∀ i : ℤ,
      ∀ᵐ ω ∂μ, |σ.kernel ν hS f i x ω| ≤ U ω := by
  let t (n : ℕ) := (Finset.range n).image Equiv.intEquivNat.symm
  let a := fun i => σ.kernel ν hS H.k (i+H.d) |x|
  let V := fun n => peakField (t n) a
  have m (n : ℕ) : HasMoments μ (V n) :=
    peak_moments (w := fun i => a i) fun i _ =>
      σ.kernel_moments ν hS P H.k _ _ (moments_abs mx.all)
  have inc (ω : Ω) : Monotone fun n => V n ω :=
    fun _ j ij => peak_le (peak_nonneg _ _) fun k hk =>
      le_peak (s := t j) (fun i => a i ω) (Finset.image_mono Equiv.intEquivNat.symm (Finset.range_mono ij) hk)
  have c := cost_mul (maxCost_poly zero_le_one H.dom.bounded)
    (show Allowance (fun p => lpNorm x p μ) from ⟨fun _ => lpNorm_nonneg,mx.cost⟩)
  obtain ⟨U,hU,b⟩ := envelope c m (fun ω => by simp [V,peakField,t])
    inc (fun n _ hp ht => H.maximum hS P (t n) mx.all hp ht)
  refine ⟨_,hU.scale H.C,fun {f} hf i => ?_⟩
  let n := Equiv.intEquivNat i + 1
  have hi : i ∈ t n := Finset.mem_image.mpr
    ⟨_,Finset.mem_range.mpr (Nat.lt_succ_self _),Equiv.symm_apply_apply _ i⟩
  have hp := H.point hS P hf i x
  filter_upwards [b,Lp.coeFn_abs (σ.kernel ν hS f i x),Lp.coeFn_smul H.C (a i),
    (Lp.coeFn_le _ _).mpr hp] with ω ho e k r
  rw [← e]
  apply r.trans
  rw [k,Pi.smul_apply,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left ((le_peak (fun i => a i ω) hi).trans (ho n)) H.dom.bounded

end Control

end QINilpotent.PaperI.Transfer
