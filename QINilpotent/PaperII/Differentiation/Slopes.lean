module

public import QINilpotent.PaperII.Differentiation.Density
public import QINilpotent.PaperII.Shared.ContactProof

/-! Almost every point is a density point of a set on which all
small horizontal difference quotients in a fixed direction lie in
a prescribed small ball. Countably many closed sets suffice. -/
@[expose] public section
namespace QINilpotent.PaperII
open MeasureTheory Measure Filter Metric Topology Set NNReal TopologicalSpace

variable {G L V : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem line_ae {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {f : ℝ → Y} (h : LocallyLipschitz f) :
    ∀ᵐ t : ℝ, DifferentiableAt ℝ f t := by
  apply LocallyBoundedVariationOn.ae_differentiableAt
  intro a b _ _
  obtain ⟨_,lip⟩ := h.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc (a := a) (b := b))
  exact lip.absolutelyContinuousOnInterval.boundedVariationOn.mono
    ((inter_subset_right).trans Icc_subset_uIcc)

def slopeSet (D : Dilations G) (f : G → V) (u : G) (a : V) (ε δ : ℝ) : Set G :=
  {x | ∀ r : ℝ, 0 < r → r < δ → dist (r⁻¹ • (f (x * D.δ r u) - f x)) a ≤ ε}

def goodDirection (D : Dilations G) (f : G → V) (x u : G) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a : V, ∃ δ > 0, fills D (slopeSet D f u a ε δ) x

variable [IsTopologicalGroup G] {D : Dilations G} {f : G → V}

theorem slopeSet_closed (hf : Continuous f) (D : Dilations G) (u : G) (a : V) (ε δ : ℝ) :
    IsClosed (slopeSet D f u a ε δ) := by
  unfold slopeSet
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun r => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (((hf.comp (continuous_id.mul continuous_const)).sub hf).const_smul
      (r : ℝ)⁻¹ |>.dist continuous_const) continuous_const

variable [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [LocallyCompactSpace G] (μ : Measure G) [IsHaarMeasure μ]

theorem ae_of_parallel {l : ℝ → G} (hl : Continuous l) {S : Set G}
    (hs : MeasurableSet S) (h : ∀ x : G, ∀ᵐ t : ℝ, x * l t ∈ S) : ∀ᵐ x ∂μ, x ∈ S := by
  have swap := ae_ae_comm (μ := μ) (ν := volume) (p := fun g (t : ℝ) => g * l t ∈ S)
    (hs.preimage (measurable_fst.mul (hl.measurable.comp measurable_snd)))
  obtain ⟨t,ht⟩ := (swap.mp (ae_of_all _ h)).exists
  simpa only [inv_mul_cancel_right] using (quasiMeasurePreserving_mul_right μ (l t)⁻¹).ae ht

variable [FiniteDimensional ℝ V] [IsIsometricSMul G G]
    {e : ExpChart G L} (P : Horizontal e D V)

theorem slope_cover (hf : LocallyLipschitz f) (v : V) {ε : ℝ} (he : 0 < ε) :
    ∀ᵐ x ∂μ, x ∈ ⋃ n : ℕ, ⋃ j : ℕ,
      slopeSet D f (P.lift v) (denseSeq V n) ε (1/(j+1)) := by
  let l := (P.lines ⊤).line ⟨v,Submodule.mem_top⟩
  have lip := (P.lines ⊤).lip ⟨v,Submodule.mem_top⟩
  apply ae_of_parallel μ (l := l) lip.continuous (MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _ => (slopeSet_closed hf.continuous _ _ _ _ _).measurableSet)
  intro x
  let g := fun t => f (x * l t)
  have lg : LocallyLipschitz g :=
    hf.comp ((isometry_mul_left x).lipschitzWith.comp lip).locallyLipschitz
  filter_upwards [line_ae lg] with t ht
  obtain ⟨n,hn⟩ := (denseRange_denseSeq V).exists_dist_lt (deriv g t) he
  have ev := ht.hasDerivAt.tendsto_slope_zero_right.eventually
    (isOpen_ball.mem_nhds (show deriv g t ∈ ball (denseSeq V n) ε from hn))
  obtain ⟨δ,hδ,sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ev
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt (show 0 < δ from hδ)
  apply mem_iUnion.mpr
  refine ⟨n,mem_iUnion.mpr ⟨j,?_⟩⟩
  intro r hr hr'
  have eq : g (t+r) = f (x * l t * D.δ r (P.lift v)) := by
    unfold g l
    rw [Lines.add,← mul_assoc,Horizontal.lift,P.dilate hr]
    rfl
  have hd : dist (r⁻¹ • (g (t+r) - g t)) (denseSeq V n) < ε := sub ⟨hr,hr'.trans hj⟩
  rw [eq] at hd
  exact hd.le

theorem ae_goodDirection (hf : LocallyLipschitz f) (v : V) :
    ∀ᵐ x ∂μ, goodDirection D f x (P.lift v) := by
  have good (k : ℕ) : ∀ᵐ x ∂μ, ∃ a : V, ∃ δ > 0,
      fills D (slopeSet D f (P.lift v) a (1/(k+1)) δ) x := by
    let S := fun n j : ℕ => slopeSet D f (P.lift v) (denseSeq V n) (1/(k+1)) (1/(j+1))
    have full : ∀ᵐ x ∂μ, ∀ n j, x ∈ S n j → fills D (S n j) x :=
      ae_all_iff.mpr fun n => ae_all_iff.mpr fun j =>
        ae_fills D μ (slopeSet_closed hf.continuous _ _ _ _ _).measurableSet
    filter_upwards [full,slope_cover μ P hf v (show (0 : ℝ) < 1/(k+1) by positivity)] with x a b
    obtain ⟨n,h⟩ := mem_iUnion.mp b
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exact ⟨_,_,by positivity,a n j hj⟩
  filter_upwards [ae_all_iff.mpr good] with x hx
  intro ε he
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt he
  obtain ⟨a,δ,pos,h⟩ := hx k
  refine ⟨a,δ,pos,fun y U hU => ?_⟩
  filter_upwards [h y U hU] with r hr
  obtain ⟨z,hz,hg⟩ := hr
  exact ⟨z,hz,fun s hs lt => (hg s hs lt).trans hk.le⟩

end QINilpotent.PaperII
