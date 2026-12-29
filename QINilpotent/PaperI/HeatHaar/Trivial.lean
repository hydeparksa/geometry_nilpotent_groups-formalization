module

public import QINilpotent.PaperI.HeatHaar.Point

/-! The constant heat kernel on a point. This discharges the zero-dimensional case without appealing to a convention about graded groups. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Module Set
open MeasureTheory Measure PaperII PaperII.Weak Filter Topology
open scoped NNReal ContDiff SchwartzMap
open Operator

namespace Heat
universe w

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] {ι : Type*} {X : ι → L} {P Q : Operator ι}
    [MeasurableSpace L] {μ ν : Measure L} [IsTopologicalGroup G] {c d : ℕ}
    {A : GradedScale e} {C : CentralFiltration e c}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} (H : Stratified e δ i c)
    [BorelSpace L] [IsAddHaarMeasure ν]

theorem on_point [Subsingleton L] :
    FischerRuzhansky.{w} A ν H.central X := by
  intro _ P d h
  let a := (ν.real univ)⁻¹
  let f : 𝓢(L,ℝ) := (HasCompactSupport.of_compactSpace (fun _ : L => a)).toSchwartzMap
    contDiff_const
  let k : 𝓢(L,ℂ) := (HasCompactSupport.of_compactSpace (fun _ : L => (a:ℂ))).toSchwartzMap
    contDiff_const
  refine ⟨⟨fun _ => k,?_,?_,?_,?_⟩⟩
  · have nz : 0 < ν.real univ := measureReal_univ_pos
    change (∫ _ : L, (a : ℂ) ∂ν) = 1
    rw [integral_const,Complex.real_smul,← Complex.ofReal_mul,mul_inv_cancel₀ nz.ne',
      Complex.ofReal_one]
  · intro r hr x
    rw [trivial_dim,pow_zero,inv_one,one_smul]
    rfl
  · exact contDiffOn_const
  intro φ
  have eq := transpose_ibp ν H X (s := fun _ => f) contDiffOn_const φ P
  have z : time (joint (fun _ => f)) = 0 := by
    funext p
    change fderiv ℝ (Function.const (L × ℝ) a) p (0,1) = 0
    rw [fderiv_const]; rfl
  simp only [spatial,joint,homogeneous_zero h.homogeneous h.degree,z] at eq
  have ew : (∫ p, φ.transpose H.central X P p * a ∂ν.prod volume) = 0 := by
    have r (x) : f x = a := rfl
    simpa only [zero_apply,Pi.zero_apply,zero_add,smul_zero,integral_zero,r] using eq
  change (∫ p, φ.transpose H.central X P p • (a:ℂ) ∂ν.prod volume) = 0
  simp only [Complex.real_smul,← Complex.ofReal_mul,integral_complex_ofReal,ew,Complex.ofReal_zero]

end Heat

end QINilpotent.PaperI.Estimates
