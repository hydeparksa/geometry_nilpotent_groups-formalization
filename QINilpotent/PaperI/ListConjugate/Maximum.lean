module

public import QINilpotent.PaperI.ListConjugate.Transfer

/-! The remaining conjugate estimate in (transfer). Linearising the maximum reduces it to the positive summation estimate at the original exponent. -/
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

variable [IsProbabilityMeasure μ] [IsInvInvariant ν] {p q : ℝ≥0∞}
    {s : Finset ℤ} {u : ℤ → Hilbert μ} {x y : Hilbert μ}
    (hp : 2 ≤ p) (ht : p ≠ ∞) (h : p.toReal.HolderConjugate q.toReal)

namespace Control

include P H hp ht h

theorem conjugate_maximum (s : Finset ℤ) (mx : HasMoments μ (x : Ω → ℝ)) :
    lpNorm (peak s (fun i => σ.kernel ν hS H.k i x) : Hilbert μ) q μ ≤
      H.price (2*H.C) p * lpNorm x q μ := by
  have K := H.price_poly (a := 2*H.C) (mul_nonneg (by norm_num) H.dom.bounded)
  let A := σ.kernel ν hS H.k
  have m := (peak_moments (s := s) (w := fun i => A i x) fun i _ =>
    σ.kernel_moments ν hS P H.k i _ mx).congr (peak_ae s (fun i => A i x)).symm
  apply test_nonnegative h m (peak_nonneg _ _) (mul_nonneg (K.nonneg _) lpNorm_nonneg)
  intro z hz mz
  obtain ⟨g,n,k,e⟩ := linearise s (fun i => A i x) hz
  have dom (w : Hilbert μ) (a : 0 ≤ w) (b : w ≤ z) : ∀ᵐ ω ∂μ, |w ω| ≤ |z ω| := by
    filter_upwards [(Lp.coeFn_nonneg _).mpr a,(Lp.coeFn_le _ _).mpr b] with ω ho h'
    rw [abs_of_nonneg ho]
    exact h'.trans (le_abs_self _)
  have mg (i : ℤ) (hi : i ∈ s) : HasMoments μ (g i : Ω → ℝ) := by
    intro r hr
    apply (mz _ hr).mono (Lp.memLp _).aestronglyMeasurable
    simpa only [Real.norm_eq_abs] using dom _ (n i hi) ((Finset.single_le_sum n hi).trans k)
  have B := lp_le_ae (moments_sum mg).meas (mz _ ht) (dom _ (Finset.sum_nonneg n) k)
  have b := (H.sum hS P n mg hp ht).trans (mul_le_mul_of_nonneg_left B (K.nonneg p))
  have a : ∀ i y t, ⟪A i y,t⟫ = ⟪y,A i t⟫ := (H.positive hS P).adj
  rw [e]
  simp_rw [← a,← sum_inner]
  exact (inner_holder h (moments_sum fun i hi =>
    σ.kernel_moments ν hS P H.k i _ (mg i hi)) mx).trans
      ((mul_le_mul_of_nonneg_right b lpNorm_nonneg).trans_eq (mul_right_comm _ _ _))

theorem conjugate_maximal (s : Finset ℤ) (mx : HasMoments μ (x : Ω → ℝ))
    {F : ℤ → C_c(G, ℝ)} (hf : ∀ i ∈ s, Regular e R N (F i)) :
    lpNorm (peak s (fun i => |σ.kernel ν hS (F i) i x|) : Hilbert μ) q μ ≤
      H.C * H.price (2*H.C) p * lpNorm x q μ := by
  let t := s.image (fun i => i + H.d)
  let a := fun i => σ.kernel ν hS H.k i |x|
  let V := peak t a
  let U := peak s (fun i => |σ.kernel ν hS (F i) i x|)
  have m : HasMoments μ (V : Ω → ℝ) :=
    (peak_moments (s := t) (w := fun i => a i) fun i _ =>
      σ.kernel_moments ν hS P H.k i _ (moments_abs mx)).congr (peak_ae _ _).symm
  have b : U ≤ H.C • V := by
    apply peak_le (smul_nonneg H.dom.bounded (peak_nonneg _ _))
    intro i hi
    apply (H.point hS P (hf i hi) i x).trans
    exact smul_le_smul_of_nonneg_left (le_peak a (Finset.mem_image_of_mem _ hi)) H.dom.bounded
  have lt : q ≠ ∞ := by
    intro eq
    have d := h.symm.pos
    simp [eq] at d
  have d := H.conjugate_maximum hS P hp ht h t (moments_abs mx)
  rw [lp_ae _ (Lp.coeFn_abs x),show lpNorm (fun ω => |x ω|) q μ =
    lpNorm x q μ from lpNorm_abs mx.meas _] at d
  calc
    lpNorm U q μ ≤ lpNorm (fun ω => H.C • V ω) q μ := by
      apply lp_le_ae (Lp.memLp _).aestronglyMeasurable (m.scale _ _ lt)
      filter_upwards [(Lp.coeFn_nonneg U).mpr (peak_nonneg _ _),(Lp.coeFn_le _ _).mpr b,
        Lp.coeFn_smul H.C V] with ω hω le e
      rw [abs_of_nonneg hω]
      exact le.trans (e.le.trans (le_abs_self _))
    _ = H.C * lpNorm V q μ := by rw [lp_scalar,abs_of_nonneg H.dom.bounded]
    _ ≤ _ := (mul_le_mul_of_nonneg_left d H.dom.bounded).trans_eq (mul_assoc _ _ _).symm

end Control

end QINilpotent.PaperI.Transfer
