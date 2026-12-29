module

public import QINilpotent.PaperI.ListChange.Size

/-! Fubini for the incoming translate. Only the large-group variable is
changed, by right translation with a fixed small-group element. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure PaperII
open scoped CompactlySupported

open Estimates

variable {G H L M : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [Group H] [MetricSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M} {p : H →* G} (hp : Continuous p)
    (law : smoothLaw e) (law' : smoothLaw d)
    {φ : Kernel d} {ψ : Kernel e} {K : Set L} {y : G}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
    {ν : Measure G} {η : Measure H} [IsHaarMeasure ν] [IsHaarMeasure η]
    {u : H → Hilbert μ} {f : G → Hilbert μ}
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ M]

omit [IsTopologicalGroup H] in
theorem unit_test (d : ExpChart H M) (η : Measure H) [IsHaarMeasure η] :
    ∃ φ : Kernel d, (∫ h, φ.val h ∂η) = 1 := by
  obtain ⟨φ,_,a,b⟩ := test_bump (e := d) (x := 1) univ_mem (Subset.refl (univ : Set H))
  have pos := (test_cont φ).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (μ := η) (test_compact φ) a (x := 1) (b.trans_ne one_ne_zero)
  refine ⟨(∫ h, φ.val h ∂η)⁻¹ • φ,?_⟩
  change (∫ h, (∫ h, φ.val h ∂η)⁻¹ * φ.val h ∂η) = 1
  rw [integral_const_mul,inv_mul_cancel₀ pos.ne']

noncomputable def spread (η : Measure H) (p : H →* G) (f : G → Hilbert μ)
    (φ : Kernel d) (ψ : Kernel e) (y : G) :=
  ∫ h, (φ.val h * ψ.val (y*p h)) • f (y*p h) ∂η

omit [IsTopologicalGroup H] in
include hp in
theorem spread_int (ν : Measure G) [IsHaarMeasure ν] (η : Measure H) [IsHaarMeasure η]
    (hf : Continuous f) (φ : Kernel d) (ψ : Kernel e) :
    Integrable (fun z : G × H => (φ.val z.2 * ψ.val (z.1*p z.2)) • f (z.1*p z.2)) (ν.prod η) := by
  have : SigmaCompactSpace G := e.exp.symm.isClosedEmbedding.sigmaCompactSpace
  have : SigmaCompactSpace H := d.exp.symm.isClosedEmbedding.sigmaCompactSpace
  have : SecondCountableTopology G := e.exp.symm.secondCountableTopology
  have : SecondCountableTopology H := d.exp.symm.secondCountableTopology
  have ct : Continuous (fun z : G × H => z.1*p z.2) := continuous_fst.mul (hp.comp continuous_snd)
  apply (((test_cont φ).comp continuous_snd).mul
    ((test_cont ψ).comp ct)).smul (hf.comp ct) |>.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    (((test_compact ψ).isCompact.mul ((test_compact φ).isCompact.image hp).inv).prod
      (test_compact φ))
  rintro ⟨y,h⟩ z
  change (φ.val h * ψ.val (y*p h)) • f (y*p h) ≠ 0 at z
  have a : h ∈ tsupport φ.val := subset_tsupport _ (fun b => z (by
    simp only [b,zero_mul,zero_smul]))
  have b : y*p h ∈ tsupport ψ.val := subset_tsupport _ (fun t => z (by
    simp only [t,mul_zero,zero_smul]))
  exact ⟨⟨y*p h,b,(p h)⁻¹,inv_mem_inv.mpr (mem_image_of_mem _ a),mul_inv_cancel_right _ _⟩,a⟩

omit [IsTopologicalGroup H] in
include hp in
theorem spread_pair (ν : Measure G) [IsHaarMeasure ν] [IsMulRightInvariant ν]
    (η : Measure H) [IsHaarMeasure η] (hf : Continuous f) (φ : Kernel d) (ψ : Kernel e) :
    Integrable (spread η p f φ ψ) ν ∧
    (∫ y, spread η p f φ ψ y ∂ν) = (∫ h, φ.val h ∂η) • pair ν f hf ψ := by
  have : SigmaCompactSpace G := e.exp.symm.isClosedEmbedding.sigmaCompactSpace
  have : SigmaCompactSpace H := d.exp.symm.isClosedEmbedding.sigmaCompactSpace
  have a := spread_int hp ν η hf φ ψ
  refine ⟨a.integral_prod_left,?_⟩
  rw [← integral_smul_const]
  unfold spread
  rw [integral_integral_swap (f := fun y h => (φ.val h * ψ.val (y*p h)) • f (y*p h)) a]
  refine integral_congr_ae (ae_of_all _ fun h => ?_)
  dsimp only
  rw [pair_apply,← integral_smul]
  simpa only [smul_smul] using integral_mul_right_eq_self
    (fun y => φ.val h • (ψ.val y • f y)) (p h) (μ := ν)

end QINilpotent.PaperI.Transfer
