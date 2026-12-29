module

public import QINilpotent.PaperII.SymbolTestComplex.Bundle

/-! A common order of differential vanishing suffices for both real and imaginary parts. -/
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
variable {η : Form L (n+1)}

theorem Data.fixes_of_killed (h : Data f vol F q τ)
    (p : Normalised H.horizontal vol F) {m : ℕ} (d : B ∈ cycles e D n q)
    (z : killed (horizontal (stratifiedLaw H) univ i) m (h.U B 1))
    (s : essentialBlock H.horizontal vol F a.toLinearMap) :
    pushChain (extend H (operator a)) _ B τ = B τ := by
  obtain ⟨_,hf,hi⟩ := p.bilip
  obtain ⟨C,c⟩ := sampled_bound H vol hf hi B τ
  have t := (H.pansu_field vol hf.locallyLipschitz).postcomp (sampled_cont B τ)
  obtain ⟨r,k⟩ := Represents.constant H (h.represents d) t c z
  have l := essential_value (H := H) (a := 1) hf hi k p.essential
  have j := essential_value (H := H) hf hi k s
  rw [show operator (1 : V ≃ₗ[ℝ] V) = 1 from rfl,extend_one] at l
  exact j.trans l.symm

namespace Paired
variable (p : Paired f vol F q τ η)

def NoSymbol (p : Paired f vol F q τ η) :=
  ∀ ξ : V →ₗ[ℝ] ℂ, ξ ≠ 0 → ∀ w, Character ((act H).comp i) p.U ξ w → w = 0

omit [BorelSpace G] [IsHaarMeasure vol] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [SecondCountableTopology G] in
theorem words (l : List V) (B : Chain L (n+1)) (ψ : Kernel e) :
    ∃ r s : ℝ,
      word (horizontal (stratifiedLaw H) univ i) l (p.re.U B 1) ψ = r ∧
      word (horizontal (stratifiedLaw H) univ i) l (p.im.U B 1) ψ = s ∧
      word (horizontal (stratifiedLaw H) univ i) l (p.U B 1) ψ = r + Complex.I * s := by
  induction l generalizing ψ with
  | nil =>
    simp only [word,List.map_nil,List.prod_nil,one_apply_eq_self,p.apply,p.re.row,p.im.row]
    exact ⟨_,_,rfl,rfl,rfl⟩
  | cons u l ih =>
    obtain ⟨r,s,h,k,m⟩ := ih (testField (stratifiedLaw H) univ (i u) ψ)
    refine ⟨-r,-s,?_⟩
    unfold horizontal at h k m
    simp only [word_cons,mul_apply_eq_comp,horizontal,LinearMap.comp_apply,weakField_apply,
      h,k,m,Complex.ofReal_neg,mul_neg]
    exact ⟨trivial,trivial,by ring⟩

omit [BorelSpace G] [IsHaarMeasure vol] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [SecondCountableTopology G] in
theorem killed_parts (test : p.NoSymbol) (B : Chain L (n+1)) :
    ∃ m, killed (horizontal (stratifiedLaw H) univ i) m (p.re.U B 1) ∧
      killed (horizontal (stratifiedLaw H) univ i) m (p.im.U B 1) := by
  obtain ⟨m,r⟩ := finite ((act_central H).reindex i) test
  have both (l : List V) (d : l.length = m) (ψ : Kernel e) :
      word (horizontal (stratifiedLaw H) univ i) l (p.re.U B 1) ψ = 0 ∧
      word (horizontal (stratifiedLaw H) univ i) l (p.im.U B 1) ψ = 0 := by
    obtain ⟨a,b,t,u,k⟩ := p.words l B ψ
    rw [← identity_word,show word ((act H).comp i) l (p.U B) = 0 from r B l d] at k
    change 0 = (a:ℂ) + Complex.I * b at k
    rw [t,u]
    have ha := congrArg Complex.re k
    have hb := congrArg Complex.im k
    simp at ha hb
    simp [← ha,← hb]
  exact ⟨m,fun l h => LinearMap.ext fun ψ => (both l h ψ).1,
    fun l h => LinearMap.ext fun ψ => (both l h ψ).2⟩

theorem fixes (N : Normalised H.horizontal vol F) (test : p.NoSymbol)
    (d : B ∈ cycles e D n q) (m : essentialBlock H.horizontal vol F a.toLinearMap) :
    pushChain (extend H (operator a)) _ B τ = B τ ∧
    pushChain (extend H (operator a)) _ B η = B η := by
  obtain ⟨_,r,s⟩ := p.killed_parts test B
  exact ⟨p.re.fixes_of_killed N d r m,p.im.fixes_of_killed N d s m⟩

end Paired

end SymbolTest

end QINilpotent.PaperII
