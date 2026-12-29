module

public import QINilpotent.PaperI.AreaCommute.Line

/-! A correlation with one compactly supported factor can be differentiated on the moving factor. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open PaperII Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak
open Estimates Transfer Areas Measure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {G L : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {Y Z : L}
    {f u v x y z u' v' : G → Hilbert μ} {φ : Kernel e}

variable [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsFiniteMeasureOnCompacts ν]
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ L]

theorem DAlong.correlation (hu : Regular u) (hv : Regular v)
    (hx : Regular x) (du : DAlong e Y u x) {K : Set G} (hK : IsCompact K)
    (h : ∀ g ∉ K, ∀ t ∈ Icc (-1:ℝ) 1, v g = 0 ∨
      along e Y u g t = 0 ∧ along e Y x g t = 0) :
    HasDerivAt (fun t => ∫ g, product (along e Y u g t) (v g) ∂ν)
      (∫ g, product (x g) (v g) ∂ν) 0 := by
  have : SecondCountableTopology G := e.exp.symm.secondCountableTopology
  have hc : Continuous (fun p : ℝ × G => p.2 * e.exp (p.1 • Y)) :=
    continuous_snd.mul (e.exp.continuous.comp (continuous_fst.smul continuous_const))
  have hd := compact_derivative ν hK
    (F := fun t g => product (along e Y u g t) (v g))
    (H := fun t g => product (along e Y x g t) (v g))
    (fun t => ((hu.comp (move_cont e Y t)).product hv).continuous)
    ((hx.comp hc).product (hv.comp continuous_snd)).continuous
  have h₀ (g : G) (hg : g ∉ K) : product (along e Y u g 0) (v g) = 0 := by
    rcases h g hg 0 (by norm_num) with hz|⟨hz,_⟩
    · rw [hz,along,product_zero (hu.all _)]
    rw [hz,product_comm,product_zero (hv.all _)]
  have h₁ (g : G) (hg : g ∉ K) (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
      product (along e Y x g t) (v g) = 0 := by
    rcases h g hg t ht with hz|⟨_,hz⟩
    · rw [hz,along,product_zero (hx.all _)]
    rw [hz,product_comm,product_zero (hv.all _)]
  simpa only [along,zero_smul,e.zero,mul_one] using!
    hd h₀ h₁ (fun g t => du.moving hu hx g (hv.all g) t)

theorem DAlong.fixed_test (hu : Regular u) (hv : Regular v)
    (hx : Regular x) (du : DAlong e Y u x) (φ : Kernel e) :
    HasDerivAt (fun t => ∫ g, φ.val g • product (v g) (along e Y u g t) ∂ν)
      (pair ν _ (hv.product hx).continuous φ) 0 := by
  have hd := du.correlation ν hu (hv.smul (test_cont φ)) hx (test_compact φ).isCompact
    (fun g hg _ _ => Or.inl (by rw [image_eq_zero_of_notMem_tsupport hg,zero_smul]))
  simpa only [pair_apply,along,product_smul (hu.all _) (hv.all _),
    product_smul (hx.all _) (hv.all _),product_comm _ (v _)] using! hd

end QINilpotent.PaperI.Areas
