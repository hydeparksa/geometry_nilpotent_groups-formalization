module

public import QINilpotent.PaperI.AreaCommute.Moving

/-! Moving the test by right invariance avoids a second derivative of the variable field. -/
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

theorem DAlong.moving_test (law : smoothLaw e) (hu : Regular u) (hv : Regular v)
    (hx : Regular x) (du : DAlong e Y u x) (φ : Kernel e) :
    HasDerivAt (fun t => ∫ g, along e Y (fun a => φ.val a • product (u a) (v g)) g t ∂ν)
      (pair ν _ (hx.product hv).continuous φ +
        pair ν _ (hu.product hv).continuous (testField law univ Y φ)) 0 := by
  let ψ := testField law univ Y φ
  let K := tsupport φ.val ∪ tsupport ψ.val
  have hk : IsCompact K := (test_compact φ).isCompact.union (test_compact ψ).isCompact
  let p (g : G × ℝ) := g.1 * (e.exp (g.2 • Y))⁻¹
  have hp : Continuous p :=
    continuous_fst.mul (e.exp.continuous.comp (continuous_snd.smul continuous_const)).inv
  let B := p '' (K ×ˢ Icc (-1:ℝ) 1)
  have hb : IsCompact B := (hk.prod isCompact_Icc).image hp
  have h₀ (g : G) (hg : g ∉ B) (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
      φ.val (g * e.exp (t • Y)) = 0 ∧ ψ.val (g * e.exp (t • Y)) = 0 := by
    have hu : g * e.exp (t • Y) ∉ K := fun hh =>
      hg ⟨(g * e.exp (t • Y),t),⟨hh,ht⟩,by simp [p]⟩
    exact ⟨image_eq_zero_of_notMem_tsupport (fun h => hu (Or.inl h)),
      image_eq_zero_of_notMem_tsupport (fun h => hu (Or.inr h))⟩
  have hd := (du.product_test law φ).correlation ν (hu.smul (test_cont φ)) hv
    ((hx.smul (test_cont φ)).add (hu.smul (test_cont ψ))) hb (fun g hg t ht =>
      Or.inr (by simp only [along,(h₀ g hg t ht).1,
        (h₀ g hg t ht).2,
        zero_smul,add_zero,and_self]))
  rw [pair_apply,pair_apply,← integral_add (pair_int ν _ (hx.product hv).continuous φ)
    (pair_int ν _ (hu.product hv).continuous ψ)]
  simpa only [along,add_product ((hx.all _).smul _) ((hu.all _).smul _) (hv.all _),
    product_comm _ (v _),product_smul (hv.all _) (hu.all _),product_smul (hv.all _) (hx.all _)]
    using! hd

variable [ν.IsMulRightInvariant]

theorem DAlong.transposed (law : smoothLaw e) (hu : Regular u) (hv : Regular v)
    (hx : Regular x) (du : DAlong e Y u x) (φ : Kernel e) :
    HasDerivAt (fun t => ∫ g, φ.val g • product (u g) (along e Y v g t) ∂ν)
      (-(pair ν _ (hx.product hv).continuous φ +
        pair ν _ (hu.product hv).continuous (testField law univ Y φ))) 0 := by
  have hd := du.moving_test ν law hu hv hx φ
  rw [← neg_zero] at hd
  have he := hd.scomp (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg
  simp only [Function.comp_def,neg_one_smul] at he
  refine he.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← integral_mul_right_eq_self (μ := ν) (fun g => φ.val g • product (u g) (along e Y v g t))
    (e.exp (-t • Y))]
  simp only [along,mul_assoc,← e.line,neg_add_cancel,zero_smul,e.zero,mul_one]

end QINilpotent.PaperI.Areas
