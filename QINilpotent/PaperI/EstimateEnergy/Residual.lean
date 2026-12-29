module

public import QINilpotent.PaperI.EstimateEnergy.ResidualTest
public import QINilpotent.PaperI.EstimateEnergy.Outer
public import QINilpotent.PaperI.EstimateEnergy.Reduction

/-!
# A common outer bound for the residuals

First collect all high estimates on one fixed box. The growth cost of
compressing a test then depends on the test order alone, with no change
of the square majorant. Differential operators have already been applied
to the distributions throughout this argument.
-/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Heat.Energy
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap
open Operator Scaling Geometry.Free

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c)
    [MeasurableSpace L] (ν : Measure L) [BorelSpace L] [IsAddHaarMeasure ν]
    {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Finite κ] {U : κ → Raw L Ω}

omit [BorelSpace L] [IsAddHaarMeasure ν] in
include C in
theorem residual_majorant (high : ∀ j, RawHigh e μ (Square μ) ν (U j)) :
    ∃ (b m : ℕ) (B : ℕ → Ω → ℝ), Square μ B ∧ ∀ᵐ ω ∂μ, ∀ n j (φ : Kernel e),
      Supported (residualBox e) φ → Cancels ν m φ → ∀ M : ℝ, 0 < M →
      SmallTest b M φ → |U j n ω (asSchwartz φ)| ≤ M * B n ω := by
  classical
  let := Fintype.ofFinite κ
  choose m hm using high
  choose b B hB estimate using fun j => (hm j).bound (residualBox_compact C)
  refine ⟨Finset.univ.sup b,Finset.univ.sup m,_,
    Square.sum Finset.univ (x := fun j n ω => |B j n ω|) (fun j _ => (hB j).abs),?_⟩
  filter_upwards [ae_all_iff.mpr estimate] with ω hω n j φ hs hc M hM ht
  have le (f : κ → ℕ) : f j ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ _)
  apply (hω j n φ hs (hc.mono (le m)) _ hM (ht.mono (le b) le_rfl)).trans
  apply mul_le_mul_of_nonneg_left _ hM.le
  exact (le_abs_self (B j n ω)).trans (Finset.single_le_sum (f := fun i => |B i n ω|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ j))

theorem residual_unit (D : Dilations G) (high : ∀ j, RawHigh e μ (Square μ) ν (U j)) :
    ∃ (b m : ℕ) (B : ℕ → Ω → ℝ), Square μ B ∧ ∀ᵐ ω ∂μ, ∀ n j (φ : Kernel e),
      UnitTest ν b m φ → localNorm ν (leftSmooth C (asSchwartz φ) (U j n ω)) ≤ |B n ω| := by
  obtain ⟨k,m,B,hB,h⟩ := residual_majorant C ν high
  obtain ⟨b,hb⟩ := window_bound C k
  let V := Real.sqrt (ν.real (closedBall (0 : L) 1))
  refine ⟨b,m,_,hB.abs.scale (V * 2^b),?_⟩
  filter_upwards [h] with ω hω n j φ hφ
  apply le_trans _ (le_abs_self _)
  rw [mul_assoc]
  refine localNorm_le ν (by positivity) (leftSmooth_continuous C _ _) ?_
  intro x hx
  obtain ⟨ψ,eq,supp,cancel,small⟩ :=
    residual_window C ν D hφ.support hφ.centred hx (hb φ hφ.support hφ.size x hx)
  rw [leftSmooth,← eq]
  exact (hω n j ψ supp cancel _ (by positivity) small).trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))

theorem residual_bound (D : Dilations G) (A : GradedScale e)
    (high : ∀ j, RawHigh e μ (Square μ) ν (U j)) :
    ∃ (b₀ m₀ d : ℕ) (B : ℕ → Ω → ℝ), Square μ B ∧
      ∀ᶠ R : ℝ in atTop, ∀ hr : 0 < R, ∀ᵐ ω ∂μ, ∀ n j, ∀ b ≥ b₀, ∀ m ≥ m₀,
        ∀ K : Kernel e, UnitTest ν b m K →
          localNorm ν (leftSmooth C (A.push (inv_pos.mpr hr) (asSchwartz K)) (U j n ω)) ≤
            R^d * |B n ω| := by
  obtain ⟨b₀,m₀,B,hB,h⟩ := residual_unit C ν D high
  obtain ⟨d,hc⟩ := compress A ν (isCompact_closedBall (0 : L) 1) b₀
  refine ⟨b₀,m₀,d,B,hB,?_⟩
  filter_upwards [hc] with R hR hr
  filter_upwards [h] with ω hω n j b hb m hm K hK
  obtain ⟨ψ,eq,hs,centred,small⟩ := hR hr hK.support hK.centred (hK.size.mono hb le_rfl)
  have hc' : Centred ν m₀ ψ := fun x y inv p hp => centred x y inv p (hp.mono hm)
  have hpos := pow_pos hr d
  have le := hω n j _ ⟨hs.smul (R^d)⁻¹,small.scale hpos,hc'.smul ν (R^d)⁻¹⟩
  rw [asSchwartz_smul,localNorm_smul,abs_of_pos (inv_pos.mpr hpos),eq] at le
  exact (inv_mul_le_iff₀ hpos).mp le

section FreeGroup
variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Finite ι] (F : Geometry.Free.Model V c) (A : GradedScale F.e)
    [MeasurableSpace F.L] [BorelSpace F.L] (ρ : Measure F.L) [IsAddHaarMeasure ρ]
    (T : Letters ι) (v : Basis ι ℝ V) (p : T.Other → ℕ)
    {q α : ℝ} {hq : 1 < q} {W : Raw F.L Ω}

/-- The two outer estimates for the precise system in `FixedRows`.
The same majorant works for all rows, scales and admissible kernels.
Only the growth exponent may depend on the chosen test derivative order.
It is fixed before the choice of the final moment order. -/
theorem outer_rows (ha : 0 < α) (scale : ExactScale A hq α W) (order : FixedOrder μ W)
    (rows : ∀ j, RawHigh F.e μ (Square μ) ρ
      (applied F.H.central (fun _ => F.i ∘ v) (adj (T.rows p j)) W)) :
    ∃ (b₀ m₀ : ℕ) (B : ℕ → Ω → ℝ), Square μ B ∧ ∀ b ≥ b₀, ∃ d : ℕ,
      ∀ᶠ R : ℝ in atTop, ∀ hr : 0 < R, ∀ᵐ ω ∂μ, ∀ n : ℕ, ∀ m ≥ m₀,
        ∀ K : Kernel F.e, UnitTest ρ b m K →
          let k := A.push (inv_pos.mpr hr) (asSchwartz K)
          localNorm ρ (leftSmooth F.H.central k (W n ω)) ≤ R^d * localSize ρ F.H.central b m (W n ω) ∧
          ∀ j, localNorm ρ (leftSmooth F.H.central k
            (applied F.H.central (fun _ => F.i ∘ v) (adj (T.rows p j)) W n ω)) ≤ R^d * |B n ω| := by
  obtain ⟨b₀,m₀,a,B,hB,h⟩ := residual_bound F.H.central ρ F.D A rows
  obtain ⟨b₁,g⟩ := outer_bound F.H.central ρ A ha scale order
  refine ⟨max b₀ b₁,m₀,B,hB,fun b hb => ?_⟩
  obtain ⟨d,hg⟩ := g b ((le_max_right _ _).trans hb)
  refine ⟨max a d,?_⟩
  filter_upwards [h,hg,eventually_ge_atTop (1:ℝ)] with R hR hgR h1 hr
  filter_upwards [hR hr,hgR hr] with ω res out n m hm K hK
  have bound := out m n K hK
  have pos : 0 ≤ localSize ρ F.H.central b m (W n ω) := by
    apply nonneg_of_mul_nonneg_right _ (pow_pos hr d)
    exact (Real.sqrt_nonneg _).trans bound
  refine ⟨bound.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ h1 (le_max_right a d)) pos),fun j => ?_⟩
  exact (res n j b ((le_max_left _ _).trans hb) m hm K hK).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (le_max_left a d)) (abs_nonneg _))

end FreeGroup
end QINilpotent.PaperI.Estimates.Heat.Energy
