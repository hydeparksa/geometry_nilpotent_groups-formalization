module

public import QINilpotent.PaperII.SymbolTestComplex.Represent

/-! The constant coefficient of a character solution belongs to the prescribed complex invariant subspace, even when that space is not closed under conjugation. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolTest
open Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {n j k r q : ℕ} {u v : V} {x y : L} {C : Chain L n} {B : Chain L (n+1)}
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {u' v' : M} {w : M →ₗ[ℝ] ℂ} {S : Submodule ℂ (M →ₗ[ℝ] ℂ)}
open MeasureTheory Measure NNReal FiniteType
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    {J K : ℝ≥0} {F : G ≃ G}
    {f : Frame H Y μ} {τ η : Form L (n+1)}
    {R : Cohomology H n q M} {P : Gauge H n} {d : Line Y μ}
    {p : Paired f vol F q τ η}

namespace Cohomology
variable (p : Paired f vol F q τ η) (N : Normalised H.horizontal vol F)
    (t : R.Displays w τ η) (stable : R.Stable S) (m : w ∈ S)
include t stable m N

theorem annihilator (B C : Chain L (n+1)) (h : ∀ l ∈ S,
    l (R.project p.re.proj B) + Complex.I * l (R.project p.re.proj C) = 0) :
    p.U B + Complex.I • p.U C = 0 := by
  obtain ⟨_,hf,hi⟩ := N.bilip
  funext σ
  apply LinearMap.ext
  intro ψ
  let r (B) (τ) (x) := ψ.val x * sample (q := q) p.re.proj B σ (pansu e D F x) τ
  have b : ∀ᵐ x ∂vol, r B τ x = r C η x ∧ r B η x = -r C τ x := by
    filter_upwards [Energy.full_blocks H vol hf hi] with x a
    obtain ⟨b,hb,hx⟩ := a
    have d := block_realises H hf hi hx
    have k := h _ (stable (mem_operators.mpr σ.property) (stable (mem_operators.mpr hb) m))
    simp only [LinearMap.comp_apply,ContinuousLinearMap.coe_coe,t.sampled _ _ σ d] at k
    have e := congrArg Complex.re k
    have j := congrArg Complex.im k
    simp only [Complex.add_re,Complex.add_im,Complex.I_mul_re,Complex.I_mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.zero_re,Complex.zero_im,zero_add,neg_zero,add_zero] at e j
    unfold r
    rw [eq_of_sub_eq_zero (show _ - _ = 0 from e),eq_neg_of_add_eq_zero_left j,mul_neg]
    exact ⟨rfl,rfl⟩
  have eq := integral_congr_ae (b.mono fun _ k => k.1)
  have ep : ∫ x, r B η x ∂vol = - ∫ x, r C τ x ∂vol := by
    rw [← integral_neg]
    exact integral_congr_ae (b.mono fun _ k => k.2)
  change p.U B σ ψ + Complex.I * p.U C σ ψ = 0
  rw [integral,integral]
  change ((∫ x, r B τ x ∂vol : ℝ) : ℂ) + Complex.I * ((∫ x, r B η x ∂vol : ℝ) : ℂ) +
    Complex.I * (((∫ x, r C τ x ∂vol : ℝ) : ℂ) + Complex.I * ((∫ x, r C η x ∂vol : ℝ) : ℂ)) = 0
  rw [eq,ep]
  apply Complex.ext <;> simp

theorem row_mem {ξ : V →ₗ[ℝ] ℂ} {b : Chain L (n+1) →ₗ[ℝ] ℂ}
    (h : Character ((act H).comp i) p.U ξ b) :
    ∃ l ∈ S, ∀ C, l (R.project p.re.proj C) = b C := by
  obtain ⟨χ,c⟩ := h.factor_zero
  have a (B C) (d : ∀ l ∈ S,
      l (R.project p.re.proj B) + Complex.I * l (R.project p.re.proj C) = 0) :
      b B + Complex.I * b C = 0 := by
    have z := congrArg χ (annihilator p N t stable m B C d)
    rwa [map_add,map_smul,c,c,map_zero,smul_eq_mul] at z
  have k : (R.project p.re.proj).ker ≤ b.ker := by
    intro B h
    have z := a B 0 (fun l _ => by rw [LinearMap.mem_ker.mp h,map_zero,map_zero,map_zero,mul_zero,add_zero])
    rwa [map_zero,mul_zero,add_zero,← LinearMap.mem_ker] at z
  obtain ⟨l,e⟩ := factor_add k
  refine ⟨l,member ?_,e⟩
  intro x y g
  obtain ⟨B,rfl⟩ := R.project_onto p.re.proj x
  obtain ⟨C,rfl⟩ := R.project_onto p.re.proj y
  rw [e,e]
  exact a B C g

end Cohomology

end SymbolTest

end QINilpotent.PaperII
