module

public import QINilpotent.PaperII.SymbolTestLiouville.Constancy

/-! Complexify the cohomology coefficients using the same real gauge on both parts. -/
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

structure Paired (f : Frame H Y μ) (vol : Measure G) (F : G ≃ G) (q : ℕ)
    (τ η : Form L (n+1)) where
  re : Data f vol F q τ
  im : Data f vol F q η
  same : re.proj = im.proj

theorem paired (g : Generated (fullGroup H.horizontal) Y μ) (f : Frame H Y μ)
    (vol : Measure G) [IsHaarMeasure vol] (hf : LocallyLipschitz F)
    (a : τ ∈ cocycles H (n+1) q) (b : η ∈ cocycles H (n+1) q) :
    Nonempty (Paired f vol F q τ η) := by
  obtain ⟨r⟩ := data g f vol hf a
  obtain ⟨s,t⟩ := data_with r.proj f vol hf b
  exact ⟨r,s,t.symm⟩

namespace Paired
variable (p : Paired f vol F q τ η)

noncomputable def U := p.re.U + Complex.I • p.im.U
noncomputable def γ := p.re.γ + Complex.I • p.im.γ

omit [BorelSpace G] [IsHaarMeasure vol] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [SecondCountableTopology G] in
theorem cov : Covariant H p.U := by
  intro σ C
  simp only [U,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,
    p.re.cov σ,p.im.cov σ]

omit [BorelSpace G] [IsHaarMeasure vol] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [SecondCountableTopology G] in
theorem normal : Normal f (act H) p.re.proj q p.U p.γ := by
  constructor
  · intro C
    have e : lower f (act H) p.γ C = lower f (act H) p.re.γ C +
        Complex.I • lower f (act H) p.im.γ C := by
      simp only [γ,lower,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,
        Finset.sum_add_distrib,Finset.smul_sum]
    rw [e,γ,LinearMap.add_apply,LinearMap.smul_apply,add_add_add_comm,p.re.normal.closed,
      ← smul_add,p.im.normal.closed,smul_zero,zero_add]
  · intro j h C d
    rw [γ,LinearMap.add_apply,LinearMap.smul_apply,p.re.normal.small h d,
      p.im.normal.small h d,smul_zero,zero_add]
  · intro C d
    simp only [γ,U,LinearMap.add_apply,LinearMap.smul_apply,p.re.normal.base d,p.im.normal.base d]
  · intro j h C d
    simp only [γ,LinearMap.add_apply,LinearMap.smul_apply,p.re.normal.fixed h d,p.im.normal.fixed h d,p.same]

omit [BorelSpace G] [IsHaarMeasure vol] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [SecondCountableTopology G] in
theorem apply (C : Chain L (n+1)) (σ : fullGroup H.horizontal) (ψ : Kernel e) :
    p.U C σ ψ = p.re.U C σ ψ + Complex.I * p.im.U C σ ψ := rfl

end Paired

end SymbolTest

end QINilpotent.PaperII
