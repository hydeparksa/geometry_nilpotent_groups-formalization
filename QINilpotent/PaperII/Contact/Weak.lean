module

public import QINilpotent.PaperII.Contact.Integration
public import QINilpotent.PaperII.Contact.Low

/-! The contact equations of red:contact tested against arbitrary
compactly supported smooth functions. The differential is computed
in the source group and the values lie in its Lie algebra. -/
@[expose] public section
namespace QINilpotent.PaperII.Stratified
open Module NNReal MeasureTheory Measure Filter Topology Metric Set
open scoped ContDiff
open Weak

variable {G L V Y : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    [IsTopologicalGroup G] [IsIsometricSMul G G] (H : Stratified e D i c)
    [FiniteDimensional ℝ L] [LocallyCompactSpace G] {f : G → Y}
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (μ : Measure G) [IsHaarMeasure μ]

def weakAlong (μ : Measure G) (e : ExpChart G L) (X : L) (f d : G → Y) : Prop :=
  ∀ φ : Kernel e, Integrable (fun x => φ.val x • d x) μ ∧
    (∫ x, φ.val x • d x ∂μ) = -(∫ x, field e X φ.val x • f x ∂μ)

include H in
theorem weak_of_lines [FiniteDimensional ℝ Y] (v : V)
    (hf : LocallyLipschitz f) {d : G → Y}
    (hd : ∀ᵐ x ∂μ, HasDerivAt (along e (i v) f x) (d x) 0) :
    weakAlong μ e (i v) f d := by
  intro φ
  have eq : (fun x => φ.val x • slope e (i v) f x) =ᵐ[μ] (fun x => φ.val x • d x) :=
    hd.mono fun x h => congrArg (φ.val x • ·) h.deriv
  exact ⟨(H.slope_integral μ v hf φ).1.congr eq,
    (integral_congr_ae eq).symm.trans (H.slope_ibp μ v hf φ)⟩

variable [FiniteDimensional ℝ V] {F : G → G}

noncomputable def du (F : G → G) (v : V) (x : G) :=
  i (slope e (i v) (H.offset F) x)

theorem contact_ae (hf : LocallyLipschitz F) (v : V) :
    ∀ᵐ x ∂μ, HasDerivAt (along e (i v) (displacement e F) x)
      (contactValue e (i v) (displacement e F x) (H.du F v x)) 0 := by
  filter_upwards [H.slope_ae μ v (H.offset_local hf)] with x d
  simpa only [along,zero_smul,e.zero,mul_one] using! H.contact_at hf d

theorem weak_contact (hf : LocallyLipschitz F) (v : V) :
    weakAlong μ e (i v) (displacement e F)
      (fun x => contactValue e (i v) (displacement e F x) (H.du F v x)) :=
  H.weak_of_lines μ v (H.displacement_local hf) (H.contact_ae μ hf v)

theorem weak_layer (hf : LocallyLipschitz F) (v : V) (j : ℕ) :
    weakAlong μ e (i v) (fun x => H.layer j (displacement e F x))
      (fun x => H.layer j (contactValue e (i v) (displacement e F x) (H.du F v x))) := by
  let A := (H.layer j).toContinuousLinearMap
  apply H.weak_of_lines μ v (A.lipschitzWith.locallyLipschitz.comp (H.displacement_local hf))
  exact (H.contact_ae μ hf v).mono fun _ d => A.hasFDerivAt.comp_hasDerivAt 0 d

theorem weak_second (hf : LocallyLipschitz F) (v : V) :
    weakAlong μ e (i v) (fun x => H.layer 1 (displacement e F x))
      (fun x => contactSecond e (i v) (H.layer 0 (displacement e F x)) (H.du F v x)) := by
  simpa only [du,H.contact_second] using H.weak_layer μ hf v 1

theorem weak_third (hf : LocallyLipschitz F) (v : V) :
    weakAlong μ e (i v) (fun x => H.layer 2 (displacement e F x))
      (fun x => contactThird e (i v) (H.layer 0 (displacement e F x))
        (H.layer 1 (displacement e F x)) (H.du F v x)) := by
  simpa only [du,H.contact_third] using H.weak_layer μ hf v 2

end QINilpotent.PaperII.Stratified
