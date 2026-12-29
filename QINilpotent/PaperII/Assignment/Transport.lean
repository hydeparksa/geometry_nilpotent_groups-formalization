module

public import QINilpotent.PaperII.Assignment.Lines
public import QINilpotent.PaperII.Minimal.Automorphism

/-! Choose one differential on the event as a fixed identification of the
two groups. Its Lipschitz bounds are inherited from the original map. -/
@[expose] public section
namespace QINilpotent.PaperII.Assignment
open Module Filter Topology Set Metric MeasureTheory Measure NNReal
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {P : Horizontal e D V} {E R : Submodule ℝ V}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    {S : G → Prop} {B : G ≃ G} {K J : ℝ≥0}

theorem map_back {a : V ≃ₗ[ℝ] V} (h : E.map a.toLinearMap = R) :
    R.map a.symm.toLinearMap = E := by
  rw [← h,← Submodule.map_comp]
  simp

theorem transport (T : Triangular e) (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm)
    (inv : invariantAlong P μ E S)
    (ha : ∀ᵐ x ∂μ, S x → ∃ a : V ≃ₗ[ℝ] V, blockAt P B x a.toLinearMap ∧ E.map a.toLinearMap = R)
    {x : G} (hx : x ∈ essential μ S) :
    ∃ (a : V ≃ₗ[ℝ] V) (A : G ≃* G), extendsBlock P a A ∧ E.map a.toLinearMap = R ∧
      LipschitzWith K A ∧ ∀ g ∈ P.H E, A.symm ((B x)⁻¹ * B (x * g)) ∈ P.H E := by
  obtain ⟨z,⟨hs,_⟩,hz⟩ := ((hx univ univ_mem).and_eventually ha).exists
  obtain ⟨a,⟨U,lim,gd,hl⟩,hE⟩ := hz hs
  let A := MulEquiv.ofBijective U (lim.bijective hf hi)
  have f : LipschitzWith K A := lim.lip hf
  have j : LipschitzWith J A.symm := (limitAt.symm (A := A) lim hi).tangent.lip hi
  refine ⟨a,A,⟨⟨f.continuous,j.continuous,gd⟩,hl⟩,hE,f,?_⟩
  let C := B.trans A.symm.toEquiv
  have regular : ∀ᵐ y ∂μ, S y → ∃ b, blockAt P C y b ∧ E.map b = E := by
    filter_upwards [ha] with y hy
    intro hyS
    obtain ⟨b,hb,hbE⟩ := hy hyS
    have ht := blockAt.of_graded (P := P) (A := A.symm.toMonoidHom) (a := a.symm.toLinearMap)
      (inverse_graded (A := A) gd) (inverse_lift (A := A) (a := a) hl) (B y)
    exact ⟨_,ht.comp hb j,by rw [Submodule.map_comp,hbE,map_back hE]⟩
  intro g hg
  rw [map_mul,map_inv]
  exact (support_leaf T (B := C) (j.comp hf) (hi.comp f) inv regular x hx g hg).2

end QINilpotent.PaperII.Assignment
