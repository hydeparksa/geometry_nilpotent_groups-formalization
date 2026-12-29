module

public import QINilpotent.PaperI.EstimateEnergy.Rows
public import QINilpotent.PaperI.EstimateEnergy.Recover

/-! The fixed system on free groups. The interior estimate concerns a
single smoothed distribution. Passing from this estimate to square
majorants only uses the common exceptional set of the outer estimates. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Heat.Energy
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap
open Operator Scaling Geometry.Free

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype ι] {c : ℕ} (F : Geometry.Free.Model V c) (A : GradedScale F.e)
    [MeasurableSpace F.L] [BorelSpace F.L] (ν : Measure F.L) [IsAddHaarMeasure ν]
    (T : Letters ι) (v : Basis ι ℝ V)

/-- Decay on the inner ball. The order of differentiation and the
outer growth exponent are fixed before the choice of the moment order. -/
def Interior (l : ℕ) : Prop :=
  ∀ b s d m₀ : ℕ, ∃ m ≥ m₀, ∃ N : ℝ, 0 ≤ N ∧
    ∀ᶠ r : ℝ in atTop, ∀ hr : 0 < r, ∃ J : ℝ,
      ∀ (W : 𝓢(F.L,ℝ) →L[ℝ] ℝ) (U B : ℝ), 0 ≤ U →
      (∀ φ : Kernel F.e, UnitTest ν b m φ →
        localNorm ν (leftSmooth F.H.central (asSchwartz φ) W) ≤ U) →
      ∀ K : Kernel F.e, UnitTest ν b m K →
        let k := A.push (inv_pos.mpr (pow_pos hr l)) (asSchwartz K)
        let u := leftSmooth F.H.central k W
        localNorm ν u ≤ (r^l)^d * U →
        (∀ j, localNorm ν (leftSmooth F.H.central k
          (W.comp (onS F.H.central (F.i ∘ v) (adj (T.rows (fun _ => 2) j))))) ≤
          (r^l)^d * |B|) →
        Real.sqrt (∫ x in closedBall 0 (1/4), (u x)^2 ∂ν) ≤ N / r^s * U + J * |B|

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q α : ℝ} (hq : 1 < q)

theorem rows_of_interior (ha : 0 < α) {l : ℕ} (hl : 0 < l)
    (inner : Interior F A ν T v l) : FixedRows F A ν hq T v μ α (fun _ => 2) := by
  intro W scale order rows
  obtain ⟨b₀,m₀,B,hB,out⟩ := outer_rows F A ν T v _ ha scale order rows
  obtain ⟨b₁,_,_,growth⟩ := localSize_growth ν F.H.central ha scale order
  suffices ∃ (b m : ℕ) (H : ℕ → Ω → ℝ), Square μ H ∧ ∀ᵐ ω ∂μ, ∀ n,
      localSize ν F.H.central b m (W n ω) ≤ H n ω ∧ ∀ K : Kernel F.e, UnitTest ν b m K →
        localNorm ν (leftSmooth F.H.central (asSchwartz K) (W n ω)) ≤ H n ω by
    obtain ⟨_,_,_,h,s⟩ := this
    apply recover_high F.H.central ν F.D ha scale h
    filter_upwards [s] with ω hω n
    exact (hω n).2
  apply localSize_square F.H.central ν A ha scale order hB hl (r := 1/4) (by norm_num)
  intro k s
  let b := max b₀ (max b₁ k)
  obtain ⟨d,hout⟩ := out b (le_max_left _ _)
  obtain ⟨m,hm,N,hN,hi⟩ := inner b s d m₀
  refine ⟨b,(le_max_right _ _).trans (le_max_right _ _),m,N,hN,?_⟩
  have large := tendsto_pow_atTop_atTop_of_one_lt hq
  have large' := (tendsto_pow_atTop_atTop_of_one_lt (one_lt_pow₀ hq hl.ne'))
  filter_upwards [large.eventually hi,large'.eventually hout] with i h₁ h₂
  have hp := pow_pos (zero_lt_one.trans hq) i
  obtain ⟨J,gain⟩ := h₁ hp
  refine ⟨J,?_⟩
  rw [← pow_mul,Nat.mul_comm, pow_mul] at h₂
  filter_upwards [growth,h₂ (pow_pos hp l)] with ω gr outer n K hK
  obtain ⟨_,g⟩ := gr
  have bound := (g b ((le_max_left _ _).trans (le_max_right _ _)) m (n+l*i)).2
  have pos := (Real.sqrt_nonneg _).trans (bound K hK)
  have both := outer (n+l*i) m hm K hK
  have law := gain _ _ (B (n+l*i) ω) pos bound K hK both.1 both.2
  have eq : A.push (inv_pos.mpr (pow_pos (zero_lt_one.trans hq) (l*i))) =
      A.push (inv_pos.mpr (pow_pos hp l)) := by
    ext f x
    rw [A.push_inv (pow_pos (zero_lt_one.trans hq) (l*i)),A.push_inv (pow_pos hp l),Nat.mul_comm l i,pow_mul]
  rw [eq]
  exact law

end QINilpotent.PaperI.Estimates.Heat.Energy
