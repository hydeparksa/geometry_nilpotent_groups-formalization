module

public import QINilpotent.PaperI.ListTransfer.Root

/-! Paper I §4, the positive square bound over a fixed compact set. -/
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

variable {K : Set G}

namespace Control

include hS P H

omit [T2Space G] in
theorem positive_sum (hz : Function.Injective z)
    (m : ∀ n, HasMoments μ (u n : Ω → ℝ)) (pos : ∀ n, 0 ≤ u n)
    (hU : PolyMoments μ U)
    (b : ∀ a : Finset ℕ, ∀ᵐ ω ∂μ, ∑ n ∈ a, u n ω ≤ U ω) :
    ∃ V, PolyMoments μ V ∧ ∀ a : Finset ℕ, ∀ᵐ ω ∂μ,
      ∑ n ∈ a, σ.kernel ν hS H.k (z n) (u n) ω ≤ V ω := by
  let v := fun n => σ.kernel ν hS H.k (z n) (u n)
  have mv (n : ℕ) := σ.kernel_moments ν hS P H.k (z n) _ (m n)
  have zero : ∀ᵐ ω ∂μ, ∀ n, 0 ≤ v n ω := ae_all_iff.mpr fun n =>
    (Lp.coeFn_nonneg _).mpr ((H.positive hS P).pos (z n) (pos n))
  let C := H.price (2*H.C)
  have c : Allowance C := H.price_poly (mul_nonneg (by norm_num) H.dom.bounded)
  let V := fun N ω => ∑ n ∈ Finset.range N, |v n ω|
  have inc (ω : Ω) : Monotone fun N => V N ω := fun _ _ ij =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ij) (fun _ _ _ => abs_nonneg _)
  have all (N : ℕ) : HasMoments μ (V N) := HasMoments.sum _ fun n _ => (mv n).abs
  have bd (N : ℕ) (p : ℝ≥0∞) (hp : 2 ≤ p) (ht : p ≠ ∞) :
      lpNorm (V N) p μ ≤ C p * lpNorm U p μ := by
    have e : V N =ᵐ[μ] (∑ n ∈ Finset.range N, v n : Hilbert μ) := by
      filter_upwards [zero,Lp.coeFn_fun_finsetSum (Finset.range N) v] with ω ho he
      simp only [V,he,abs_of_nonneg (ho _)]
    rw [lp_ae _ e]
    have a := H.sum hS P (u := extend z u) (s := (Finset.range N).image z)
      (fun _ _ => pos _) (fun i _ => extend_moments z m i) hp ht
    simp only [Finset.sum_image hz.injOn,extend_val hz] at a
    apply a.trans
    apply mul_le_mul_of_nonneg_left _ (c.nonneg _)
    apply lp_le_ae (Lp.memLp _).aestronglyMeasurable (hU.all _ ht)
    filter_upwards [b (Finset.range N),Lp.coeFn_fun_finsetSum (Finset.range N) u,
      ae_all_iff.mpr (fun n => (Lp.coeFn_nonneg _).mpr (pos n))] with ω ho he z
    rwa [he,abs_of_nonneg (Finset.sum_nonneg fun n _ => z n),
      abs_of_nonneg ((Finset.sum_nonneg fun n _ => z n).trans ho)]
  obtain ⟨W,hW,h⟩ := envelope (cost_mul c (poly_norm hU)) all (fun ω => by simp [V]) inc bd
  refine ⟨W,hW,fun a => ?_⟩
  obtain ⟨n,hs⟩ := a.exists_nat_subset_range
  filter_upwards [h] with ω ho
  exact (Finset.sum_le_sum fun i _ => le_abs_self (v i ω)).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)).trans (ho n))

theorem positive_compact (hK : IsCompact K) (hz : Function.Injective z)
    (m : ∀ n, HasMoments μ (u n : Ω → ℝ)) (pos : ∀ n, 0 ≤ u n)
    (hU : PolyMoments μ U)
    (b : ∀ a : Finset ℕ, ∀ᵐ ω ∂μ, ∑ n ∈ a, u n ω ≤ U ω) :
    ∃ V, PolyMoments μ V ∧ ∀ a : Finset ℕ, ∀ᵐ ω ∂μ,
      ∑ n ∈ a, (∫ g in K, S.T (σ.act (z n) g) (u n) ∂ν : Hilbert μ) ω ≤ V ω := by
  obtain ⟨d,W,hw,c⟩ := H.average hS P hK
  have inj : Function.Injective (fun n => z n + d) :=
    fun _ _ he => hz (add_right_cancel he)
  obtain ⟨V,hV,a⟩ := H.positive_sum hS P inj m pos hU b
  refine ⟨_,hV.scale W,fun s => ?_⟩
  filter_upwards [a s,ae_all_iff.mpr (fun n => (Lp.coeFn_le _ _).mpr (c (z n) (pos n))),
    ae_all_iff.mpr (fun n => Lp.coeFn_smul W (σ.kernel ν hS H.k (z n+d) (u n)))]
    with ω ho he k
  apply le_trans _ (mul_le_mul_of_nonneg_left ho hw)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun n _ => (he n).trans_eq (k n)

theorem square_compact (hK : IsCompact K) (hz : Function.Injective z)
    {B : ℕ → Ω → ℝ} (m : Square μ B) :
    Square μ (fun n ω => Real.sqrt
      ((∫ g in K, S.T (σ.act (z n) g) (asVector (m.all n).sq) ∂ν : Hilbert μ) ω)) := by
  obtain ⟨V,hV,a⟩ := square_vector_sum m
  have pos (n : ℕ) := asVector_pos (m.all n).sq (fun ω => sq_nonneg _)
  obtain ⟨W,hW,b⟩ := H.positive_compact hS P hK hz
    (fun n => asVector_all (m.all n).sq) pos hV a
  exact square_of_sum (fun n => integral_nonneg fun _ => P.nonneg _ (pos n)) hW b

end Control

end QINilpotent.PaperI.Transfer
