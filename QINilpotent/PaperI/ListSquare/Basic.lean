module

public import QINilpotent.PaperI.PowerCost.Scale

/-! Paper I §3. A single random bound for all finite square sums records
both almost sure square summability and polynomial growth of the moment norms. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The uniform single-scale estimate, with the scale outside the moment norm. -/
structure BoundedSeq (μ : Measure Ω) (B : ℕ → Ω → ℝ) : Prop where
  all : ∀ n, HasMoments μ (B n)
  bound : ∃ K : ℝ≥0∞ → ℝ, Allowance K ∧
    ∀ n, ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ → lpNorm (B n) p μ ≤ K p

/-- The square estimate in every finite moment. -/
structure Square (μ : Measure Ω) (B : ℕ → Ω → ℝ) : Prop where
  all : ∀ n, HasMoments μ (B n)
  majorant : ∃ U : Ω → ℝ, PolyMoments μ U ∧
    ∀ s : Finset ℕ, ∀ᵐ ω ∂μ, ∑ n ∈ s, B n ω ^ 2 ≤ U ω ^ 2

variable {μ : Measure Ω} {B C : ℕ → Ω → ℝ} {U V : Ω → ℝ} {p : ℝ≥0∞}

theorem lp_le_ae (m : AEStronglyMeasurable U μ) (h : MemLp V p μ) (e : ∀ᵐ ω ∂μ, |U ω| ≤ |V ω|) :
    lpNorm U p μ ≤ lpNorm V p μ :=
  ENNReal.toReal_mono h.eLpNorm_ne_top (eLpNorm_mono_ae m e)

theorem PolyMoments.of_le (h : PolyMoments μ V) (m : AEStronglyMeasurable U μ)
    (e : ∀ᵐ ω ∂μ, |U ω| ≤ |V ω|) : PolyMoments μ U :=
  ⟨fun p hp => (h.all p hp).mono m e,h.cost.mono fun _ _ ht => lp_le_ae m (h.all _ ht) e⟩

theorem PolyMoments.abs (h : PolyMoments μ U) : PolyMoments μ (fun ω => |U ω|) :=
  h.of_le h.all.meas.norm (Eventually.of_forall fun _ => (abs_abs _).le)

theorem PolyMoments.scale (h : PolyMoments μ U) (c : ℝ) :
    PolyMoments μ (fun ω => c * U ω) :=
  ⟨fun _ ht => (h.all _ ht).const_smul c,
    (h.cost.scale (abs_nonneg c)).mono fun p _ _ => (lp_scalar p c U).le⟩

theorem BoundedSeq.poly (h : BoundedSeq μ B) (n : ℕ) : PolyMoments μ (B n) := by
  obtain ⟨_,hk,b⟩ := h.bound
  exact ⟨h.all n,hk.cost.mono (b n)⟩

theorem Square.bounded (h : Square μ B) : BoundedSeq μ B := by
  obtain ⟨U,hU,b⟩ := h.majorant
  refine ⟨h.all,_,⟨fun _ => lpNorm_nonneg,hU.cost⟩,fun n p _ ht => ?_⟩
  apply lp_le_ae (h.all n).meas (hU.all p ht)
  simpa only [Finset.sum_singleton,sq_le_sq] using b {n}

theorem Square.poly (h : Square μ B) (n : ℕ) : PolyMoments μ (B n) :=
  h.bounded.poly n

theorem Square.of_le (h : Square μ B) (m : ∀ n, AEStronglyMeasurable (C n) μ)
    (le : ∀ n, ∀ᵐ ω ∂μ, |C n ω| ≤ |B n ω|) : Square μ C := by
  obtain ⟨U,hU,b⟩ := h.majorant
  refine ⟨fun n p ht => (h.all n p ht).mono (m n) (le n),U,hU,fun s => ?_⟩
  filter_upwards [ae_all_iff.mpr le,b s] with ω ho hb
  exact (Finset.sum_le_sum fun n _ => sq_le_sq.mpr (ho n)).trans hb

theorem BoundedSeq.of_le (h : BoundedSeq μ B) (m : ∀ n, AEStronglyMeasurable (C n) μ)
    (le : ∀ n, ∀ᵐ ω ∂μ, |C n ω| ≤ |B n ω|) : BoundedSeq μ C := by
  obtain ⟨K,hK,b⟩ := h.bound
  exact ⟨fun n p ht => (h.all n p ht).mono (m n) (le n),K,hK,
    fun n p hp ht => (lp_le_ae (m n) (h.all n p ht) (le n)).trans (b n p hp ht)⟩

end QINilpotent.PaperI.Scaling
