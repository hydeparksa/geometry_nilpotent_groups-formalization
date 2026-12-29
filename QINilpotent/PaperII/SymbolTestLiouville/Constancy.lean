module

public import QINilpotent.PaperII.SymbolTestLiouville.Columns

/-! Constancy on all essential blocks follows by continuity from almost
everywhere constancy on the source group. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolTest
open Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {n j k r q : ℕ} {u v : V} {x y : L} {C : Chain L n} {B : Chain L (n+1)}
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L}
open MeasureTheory Measure NNReal FiniteType
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    {J K : ℝ≥0} {F : G ≃ G}
variable {f : Frame H Y μ} {τ : Form L (n+1)}

omit [SecondCountableTopology G] [BorelSpace G]
  [MeasurableSpace G] [LocallyCompactSpace G] [IsIsometricSMul G G] in
theorem identity_word (H : Stratified e D i c) (u : Bundle H) (l : List V) :
    word ((act H).comp i) l u 1 = word (horizontal (stratifiedLaw H) univ i) l (u 1) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [word_cons,word_cons,mul_apply_eq_comp,mul_apply_eq_comp,LinearMap.comp_apply,act_apply,
      lift_one,ih]
    rfl

namespace Data
variable (h : Data f vol F q τ)

def NoSymbol (h : Data f vol F q τ) :=
  ∀ ξ : V →ₗ[ℝ] ℂ, ξ ≠ 0 → ∀ w, Character ((act H).comp i) h.U ξ w → w = 0

include h in
theorem constant (hf : LipschitzWith K F) (hi : LipschitzWith J F.symm)
    (test : h.NoSymbol) (d : B ∈ cycles e D n q) :
    ∃ t, ∀ᵐ x ∂vol, sampled B τ (pansu e D F x) = t := by
  obtain ⟨C,c⟩ := sampled_bound H vol hf hi B τ
  obtain ⟨m,r⟩ := finite ((act_central H).reindex i) test
  have a := (H.pansu_field vol hf.locallyLipschitz).postcomp (sampled_cont B τ)
  refine Represents.constant H (h.represents d) a c (m := m) ?_
  intro l e
  rw [← identity_word,show word ((act H).comp i) l (h.U B) = 0 from r B l e]
  rfl

end Data

theorem essential_value (hf : LipschitzWith K F) (hi : LipschitzWith J F.symm)
    {t : ℝ} (m : ∀ᵐ x ∂vol, sampled B τ (pansu e D F x) = t)
    (p : essentialBlock H.horizontal vol F a.toLinearMap) :
    sampled B τ (extend H (operator a)) = t := by
  refine p.closed (S := {A | sampled B τ (extend H A) = t})
    (isClosed_eq ((sampled_cont B τ).comp (extend_cont H)) continuous_const) ?_
  filter_upwards [m,Energy.full_blocks H vol hf hi] with x h d
  obtain ⟨b,_,r⟩ := d
  intro u s
  rw [s.unique r]
  change sampled B τ (extend H (operator b)) = t
  rwa [extend_eq (block_realises H hf hi r)]

theorem Data.fixes (h : Data f vol F q τ) (p : Normalised H.horizontal vol F)
    (test : h.NoSymbol) (d : B ∈ cycles e D n q)
    (m : essentialBlock H.horizontal vol F a.toLinearMap) :
    pushChain (extend H (operator a)) _ B τ = B τ := by
  obtain ⟨_,hf,hi⟩ := p.bilip
  obtain ⟨t,c⟩ := h.constant hf hi test d
  have s := essential_value (H := H) (a := 1) hf hi c p.essential
  have r := essential_value (H := H) hf hi c m
  rw [show operator (1 : V ≃ₗ[ℝ] V) = 1 from rfl,extend_one] at s
  exact r.trans s.symm

end SymbolTest

end QINilpotent.PaperII
