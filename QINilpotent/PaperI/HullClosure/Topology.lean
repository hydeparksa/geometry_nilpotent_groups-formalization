module

public import QINilpotent.PaperI.HullPatch.Stability
public import QINilpotent.PaperI.HullPatch.Bound

/-! Pointwise convergence inside a fixed family of charts allows moving evaluation points. Restriction to a dense sequence then gives second countability on compact families. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Metric
open scoped ContDiff

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    {L M : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M}
variable [IsTopologicalGroup G] [IsTopologicalGroup H]
    {B : Set G} {R : Set H} {K : ℕ} (law : smoothLaw e) (out : smoothLaw d)
    (b₀ : IsCompact B) (b₁ : B ∈ 𝓝 (1:G)) (r₀ : IsCompact R) (r₁ : R ∈ 𝓝 (1:H))

variable {A : Atlas L M} {E : Set (G → H)} (fits : ∀ f ∈ E, A.Fits e d f)

include law out fits

theorem joint : Continuous (fun z : E × G => z.1.val z.2) := by
  obtain ⟨C,_,bd⟩ := A.uniform law out
  apply continuous_iff_continuousAt.mpr
  rintro ⟨f,x⟩
  let l := 𝓝 (f,x)
  let t (z : E × G) := e.exp.symm (x⁻¹*z.2)
  have ht : Tendsto t l (𝓝 0) := by
    have hc : Continuous t := e.exp.symm.continuous.comp (continuous_const.mul continuous_snd)
    simpa only [t,inv_mul_cancel,log_one] using hc.tendsto (f,x)
  let w (z : E × G) := d.exp.symm ((z.1.val x)⁻¹ * z.1.val z.2)
  have hw : Tendsto w l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa only [norm_zero,mul_zero] using ht.norm.const_mul C)
    filter_upwards [ht.eventually (closedBall_mem_nhds _ A.pos)] with z hz
    have h := bd _ (fits _ z.1.property) x (t z)
      (by rwa [dist_zero_right] at hz)
    simpa only [w,t,e.exp.apply_symm_apply,mul_inv_cancel_left] using h
  have hh : Continuous (fun z : E × G => z.1.val x) :=
    (continuous_apply _).comp (continuous_subtypeVal.comp continuous_fst)
  have he := (hh.tendsto (f,x)).mul ((d.exp.continuous.tendsto 0).comp hw)
  simpa only [Function.comp_def,w,d.exp.apply_symm_apply,d.zero,mul_one,mul_inv_cancel_left]
    using! he

theorem continuous_map (f : E) : Continuous f.val :=
  (joint law out fits).comp (continuous_const.prodMk continuous_id)

theorem second_countable [FiniteDimensional ℝ M] (hc : IsCompact E) :
    SecondCountableTopology E := by
  let _ := isCompact_iff_compactSpace.mp hc
  let _ := d.exp.symm.secondCountableTopology
  let _ := e.exp.symm.secondCountableTopology
  let _ := d.exp.t2Space
  obtain ⟨a,ha⟩ := TopologicalSpace.exists_dense_seq G
  let p : E → ℕ → H := fun f n => f.val (a n)
  have hp : Continuous p := continuous_pi fun _ => (continuous_apply _).comp continuous_subtypeVal
  have hi : Function.Injective p := fun f g h => Subtype.ext (ha.equalizer
    (continuous_map law out fits f) (continuous_map law out fits g) h)
  exact (hp.isClosedEmbedding hi).isInducing.secondCountableTopology

end QINilpotent.PaperI.Hull
