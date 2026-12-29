module

public import QINilpotent.PaperII.Shared.FirstOrder
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! Paper II §2, red:normal. Fubini along the translates of a single
line suffices. The conull set of translates may depend on the direction. -/
@[expose] public section
namespace QINilpotent.PaperII
open MeasureTheory Measure Filter NNReal

variable {G : Type*} [Group G] [MeasurableSpace G] {μ : Measure G}
    [SFinite μ] [IsMulLeftInvariant μ]

theorem parallel_ae [MeasurableMul₂ G] [MeasurableInv G] {l : ℝ → G}
    (hl : Measurable l) {P : G → Prop} (hp : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ g ∂μ, ∀ᵐ t : ℝ, P (g * l t) := by
  obtain ⟨B,hB,mb,zB⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  have ae : ∀ᵐ g ∂μ, g ∉ B := by simpa [ae_iff] using zB
  have swap := ae_ae_comm (μ := μ) (ν := volume) (p := fun g (t : ℝ) => g * l t ∉ B)
    (mb.compl.preimage (measurable_fst.mul (hl.comp measurable_snd)))
  have good := swap.mpr (Eventually.of_forall fun t =>
    (quasiMeasurePreserving_mul_right μ (l t)).ae ae)
  exact good.mono fun _ hg => hg.mono fun _ ht => by_contra fun nh => ht (hB nh)

variable [MetricSpace G] [SecondCountableTopology G] [BorelSpace G] [IsTopologicalGroup G]
    [IsIsometricSMul G G] [IsOpenPosMeasure μ] {L ι : Type*} [NormedAddCommGroup L]
    [NormedSpace ℝ L] {e : ExpChart G L} (T : Triangular e)
    {D : Dilations G} {E : Lines D ι} {K J : ℝ≥0}

include T in
theorem along_of_ae {F : G → G} (hf : LipschitzWith K F)
    (ha : ∀ᵐ x ∂μ, firstOrder E F x) : along F E.generators (leaf E.generators) := by
  rintro _ ⟨i,t,rfl⟩ g
  have hp := parallel_ae (E.lip i).continuous.measurable ha
  have cl := (Subgroup.closure E.generators).isClosed_topologicalClosure
  have target : IsClosed {z | (F z)⁻¹ * F (z * E.line i t) ∈ leaf E.generators} :=
    cl.preimage (show Continuous (fun z => (F z)⁻¹ * F (z * E.line i t)) from
      hf.continuous.inv.mul (hf.continuous.comp (continuous_id.mul continuous_const)))
  apply closure_minimal _ target ((dense_of_ae hp) g)
  intro x hx
  have ae : ∀ᵐ s : ℝ, firstOrder E F (x * E.line i s) := hx
  have hline := hf.comp ((isometry_mul_left x).lipschitzWith.comp (E.lip i))
  have h := curve_in_coset T hline cl (ae.mono fun s hs => hs.tangent i x s) 0 t
  simpa only [Set.mem_ofPred, Function.comp_apply, E.zero, mul_one, leaf] using h

/-- Every left coset is mapped onto the left coset through the image of its base. -/
def carriesCosets (B : G ≃ G) (H : Subgroup G) : Prop :=
  ∀ x, B '' {y | x⁻¹ * y ∈ H} = {y | (B x)⁻¹ * y ∈ H}

include T in
theorem cosets_of_ae {B : G ≃ G} (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm)
    (hn : QuasiMeasurePreserving B.symm μ μ) (ha : ∀ᵐ x ∂μ, firstOrder E B x) :
    carriesCosets B (leaf E.generators) ∧ carriesCosets B (normalLeaf E.generators) ∧
    ∀ x y, let H : Set G := normalLeaf E.generators
           Metric.infDist ((B x)⁻¹ * B y) H ≤ (K : ℝ) * Metric.infDist (x⁻¹ * y) H ∧
           Metric.infDist (x⁻¹ * y) H ≤ (J : ℝ) * Metric.infDist ((B x)⁻¹ * B y) H := by
  have f := along_of_ae T hf ha
  have back : ∀ᵐ y ∂μ, firstOrder E B.symm y := (hn.ae ha).mono fun y hy => by
    simpa using hy.inverse hi
  have i := along_of_ae T hi back
  have fn := respects_normalLeaf T hf f
  have inorm := respects_normalLeaf T hi i
  refine ⟨coset_image (respects_leaf hf.continuous f) (respects_leaf hi.continuous i),
    coset_image fn inorm, fun x y => ⟨quotient_bound hf fn x y, ?_⟩⟩
  simpa using quotient_bound hi inorm (B x) (B y)

end QINilpotent.PaperII
