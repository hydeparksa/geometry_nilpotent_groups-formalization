module

public import QINilpotent.PaperI.MarkAverage.Average

/-! Removing the mean before projecting to the ordinary first layer. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {H N V Z : Type*} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {l : ExpChart N H} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z]
    [IsProbabilityMeasure μ]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {S : Action G (Hilbert μ)}

section Fluctuation
variable {Y T : Type*} [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    [AddCommGroup T] [Module ℝ T]

noncomputable def fluct : Values Y (Hilbert μ) →ₗ[ℝ] Values Y (Hilbert μ) where
  toFun p := p - simple (mean μ p) (ones μ)
  map_add' p q := by
    apply LinearMap.ext
    intro f
    simp [simple_apply,add_smul]
    abel
  map_smul' t p := by
    apply LinearMap.ext
    intro f
    simp only [LinearMap.smul_apply,LinearMap.sub_apply,simple_apply,map_smul,smul_sub,
      RingHom.id_apply,smul_eq_mul,mul_smul]

theorem fluct_apply (p : Values Y (Hilbert μ)) :
    fluct p = p - simple (mean μ p) (ones μ) := rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem fluct_zero (hS : Stationary S) (p : Values Y (Hilbert μ)) :
    Centred S (fluct p) := by
  rw [hS.iff_centred,fluct_apply,map_sub,mean_const,sub_self]

theorem push_fluct (k : Y →ₗ[ℝ] T) (p : Values Y (Hilbert μ)) :
    push k (fluct p) = push k p - simple (k (mean μ p)) (ones μ) := by
  rw [fluct_apply,map_sub,push_simple]

end Fluctuation

structure Change (e : ExpChart G L) (S : Action G (Hilbert μ)) (l : ExpChart N H) where
  b : Values H (Hilbert μ)
  d : L →ₗ[ℝ] Values H (Hilbert μ)
  θ : L →ₗ[ℝ] Values H (Hilbert μ)
  ψ : L →ₗ[ℝ] Values H (Hilbert μ)
  log_deriv : ∀ a f, S.HasD e a (b f) (d a f)
  gauged : ∀ a, Gauged l b (d a) (θ a) (ψ a)

namespace Change
variable (D : Change e S l) (O : Ordinary l V Z)

noncomputable def original : L →ₗ[ℝ] Values V (Hilbert μ) :=
  (push O.p).comp (fluct.comp D.θ)

noncomputable def transformed : L →ₗ[ℝ] Values V (Hilbert μ) :=
  (push O.p).comp (fluct.comp D.ψ)

noncomputable def A : L →ₗ[ℝ] H := (mean μ).comp D.ψ

noncomputable def B : L →ₗ[ℝ] Z := O.q.comp ((mean μ).comp D.θ)

end Change

end QINilpotent.PaperI.Mark
