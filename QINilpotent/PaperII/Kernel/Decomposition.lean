module

public import QINilpotent.PaperII.Polynomial.Criterion
public import QINilpotent.PaperII.Volume.Haar

/-! Paper II §2, red:gradient. The range of the transposed words is
an algebraic sum. If it misses a given test, a linear functional on the
quotient detects that test. The finite type argument applies even to
this possibly discontinuous functional, so it is polynomial. -/
@[expose] public section
namespace QINilpotent.PaperII.Weak
open Module MeasureTheory Measure Filter Topology Set Metric
open scoped ContDiff

open FiniteType

section Transpose

variable {G L : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {Ω : Set G} [IsTopologicalGroup G]
    {ι : Type*} (law : smoothLaw e) (Z : ι → L)

/-- Signed transpose of a word in left invariant derivatives. -/
noncomputable def transposeWord : List ι → Test e Ω → Test e Ω
  | [], φ => φ
  | j :: w, φ => transposeWord w (-(testField law Ω (Z j) φ))

theorem word_on_test (w : List ι) (F : Functional e Ω) (φ : Test e Ω) :
    word (fun j => weakField law Ω (Z j)) w F φ = F (transposeWord law Z w φ) := by
  induction w generalizing φ with
  | nil => rfl
  | cons j w ih =>
    rw [word_cons,mul_apply_eq_comp,weakField_apply,transposeWord,← ih,map_neg]

noncomputable def wordRange (Ω : Set G) (m : ℕ) : Submodule ℝ (Test e Ω) :=
  Submodule.span ℝ {ψ | ∃ w : List ι, w.length = m ∧ ∃ φ, transposeWord law Z w φ = ψ}

theorem mem_wordRange {m : ℕ} {w : List ι} (hw : w.length = m) (φ : Test e Ω) :
    transposeWord law Z w φ ∈ wordRange law Z Ω m :=
  Submodule.subset_span ⟨w,hw,φ,rfl⟩

end Transpose

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    (ν : Measure L) [IsAddHaarMeasure ν] {Ω : Set G} {ι : Type*} {m : ℕ}

/-- Moments of ordinary degree strictly below m suffice. The support
of the primitives can be kept in the same connected open set. -/
theorem decompose (v : Basis ι ℝ V) (ho : IsOpen Ω) (hc : IsConnected Ω) (φ : Test e Ω)
    (cancel : ∀ p : L → ℂ, Poly m p → (∫ x, value φ x • p x ∂ν) = 0) :
    φ ∈ wordRange (stratifiedLaw H) (fun j => i (v j)) Ω m := by
  let R := wordRange (stratifiedLaw H) (fun j => i (v j)) Ω m
  rw [← Submodule.Quotient.mk_eq_zero R,← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro f
  let F : Functional e Ω := Complex.ofRealLI.toLinearMap.comp (f.comp R.mkQ)
  have kill : killed (horizontal (stratifiedLaw H) Ω i) m F := by
    apply killed.of_basis v
    intro w hw
    apply LinearMap.ext
    intro ψ
    rw [show (fun j => horizontal (stratifiedLaw H) Ω i (v j)) =
      (fun j => weakField (stratifiedLaw H) Ω (i (v j))) from rfl,word_on_test]
    have zero : R.mkQ (transposeWord (stratifiedLaw H) (fun j => i (v j)) w ψ) = 0 :=
      (Submodule.Quotient.mk_eq_zero R).mpr (mem_wordRange _ _ hw ψ)
    simp only [F,LinearMap.comp_apply,zero,map_zero,LinearMap.zero_apply]
  obtain ⟨p,hp,rep⟩ := polynomial_horizontal H ν ho hc kill
  exact Complex.ofReal_eq_zero.mp ((rep.2 φ).trans (cancel p hp))

end QINilpotent.PaperII.Weak
