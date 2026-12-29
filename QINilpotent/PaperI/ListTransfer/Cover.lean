module

public import QINilpotent.PaperI.ListTransfer.Sequence

/-! A fixed enlarged positive average dominates any supported integral,
including a random majorant for the change of list. -/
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
variable {K : Set G}

namespace Control

include hS P H

theorem cover (hK : IsCompact K) : ∃ d : ℤ, ∃ W : ℝ, 0 ≤ W ∧
    ∀ i : ℤ, ∀ {x : Hilbert μ}, 0 ≤ x → ∀ {u : G → Hilbert μ}, Integrable u ν →
    (∀ g ∉ K, u g = 0) → (∀ g ∈ K, |u g| ≤ S.T (σ.act i g) x) →
    |∫ g, u g ∂ν| ≤ W • σ.kernel ν hS H.k (i+d) x := by
  obtain ⟨B,_,inc⟩ := disc_large e hK
  obtain ⟨d,a,ha,low⟩ := H.bubble.cover H.shrinks B
  refine ⟨d,a⁻¹,by positivity,?_⟩
  intro i x hx u hi out b
  rw [← σ.kernel_expand ν hS H.haar,DyadicLaw.kernel_apply,← integral_smul]
  apply abs_integral hi ((σ.kernel_int ν hS (σ.expand e d H.k) i x).smul a⁻¹)
  intro g
  rw [Pi.smul_apply,← mul_smul]
  have nn := P.nonneg (σ.act i g) hx
  by_cases hg : g ∈ K
  · apply (b g hg).trans
    have le : 1 ≤ a⁻¹ * σ.expand e d H.k g :=
      (inv_mul_cancel₀ ha.ne').ge.trans (mul_le_mul_of_nonneg_left (low g (inc hg))
        (inv_nonneg.mpr ha.le))
    simpa only [one_smul] using smul_le_smul_of_nonneg_right le nn
  rw [out g hg,abs_zero]
  exact smul_nonneg (mul_nonneg (inv_nonneg.mpr ha.le)
    (mul_nonneg (σ.factor_pos e d).le (H.bubble.nonneg _))) nn

theorem average [T2Space G] (hK : IsCompact K) : ∃ d : ℤ, ∃ W : ℝ, 0 ≤ W ∧
    ∀ i : ℤ, ∀ {x : Hilbert μ}, 0 ≤ x →
    (∫ g in K, S.T (σ.act i g) x ∂ν) ≤ W • σ.kernel ν hS H.k (i+d) x := by
  obtain ⟨d,W,hw,b⟩ := H.cover hS P hK
  refine ⟨d,W,hw,?_⟩
  intro i x hx
  have int := ((hS x).comp (σ.cont i)).continuousOn.integrableOn_compact (μ := ν) hK
  rw [← integral_indicator hK.measurableSet]
  apply (le_abs_self _).trans
  refine b i hx (int.integrable_indicator hK.measurableSet) (fun g hg => indicator_of_notMem hg _) ?_
  intro g hg
  rw [indicator_of_mem hg,abs_of_nonneg (P.nonneg _ hx)]

theorem square_integral [IsProbabilityMeasure μ] [IsInvInvariant ν] [T2Space G]
    (hK : IsCompact K) {u : ℕ → Hilbert μ}
    (m : Square μ (fun n => (u n : Ω → ℝ))) {z : ℕ → ℤ} (hz : Function.Injective z)
    (pos : ∀ n, 0 ≤ u n) {v : ℕ → G → Hilbert μ}
    (hi : ∀ n, Integrable (v n) ν) (out : ∀ n g, g ∉ K → v n g = 0)
    (b : ∀ n g, g ∈ K → |v n g| ≤ S.T (σ.act (z n) g) (u n)) :
    Square μ (fun n => ((∫ g, v n g ∂ν : Hilbert μ) : Ω → ℝ)) := by
  obtain ⟨d,W,_,c⟩ := H.cover hS P hK
  have inj : Function.Injective (fun n => z n + d) :=
    fun _ _ he => hz (add_right_cancel he)
  apply ((H.square hS P H.regular inj m).scale W).of_le
    (fun n => (Lp.memLp _).aestronglyMeasurable)
  intro n
  let y := σ.kernel ν hS H.k (z n+d) (u n)
  have he := c (z n) (pos n) (hi n) (out n) (b n)
  filter_upwards [(Lp.coeFn_le _ _).mpr he,Lp.coeFn_abs (∫ g, v n g ∂ν : Hilbert μ),
    Lp.coeFn_smul W y] with ω ho e k
  rw [e,k,Pi.smul_apply,smul_eq_mul] at ho
  exact ho.trans (le_abs_self _)

end Control

end QINilpotent.PaperI.Transfer
