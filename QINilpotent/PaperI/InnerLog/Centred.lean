module

public import QINilpotent.PaperI.InnerLog.Segment

/-! The centred Hilbert-space integral agrees almost everywhere with the marked logarithm. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
variable [IsTopologicalGroup H] {m : ℕ} (D : CentralFiltration d m)
variable [IsProbabilityMeasure μ]
namespace Cocycle
variable {F : Cocycle μ G d}
variable {x y : Ω → M} {α β : L →ₗ[ℝ] Values M (Hilbert μ)}
    {N J : Submodule ℝ M}
variable (v : F.Velocity e θ) (r : F.Acts S) (strong : S.Strong) (hN : d.ideal N)
    (l : Dual ℝ M) (kill : ∀ z ∈ derived d N, l z = 0)
    {a : L} (hθ : Concentrated N θ) (ha : mean μ (θ a) ∈ N)

include v r D hN kill hθ

include strong

theorem Velocity.inner_centred (g : G) (hg : mean μ (θ (e.exp.symm g)) ∈ N) :
    Scalar.integral e S ((fluct.comp θ).flip l) g =
      F.row l g - l (mean μ (θ (e.exp.symm g))) • ones μ := by
  let a := e.exp.symm g
  let c := l (mean μ (θ a)) • ones μ
  have he (t : ℝ) : Scalar.segment e S ((fluct.comp θ).flip l) a t =
      Scalar.segment e S (θ.flip l) a t - c := by
    change S.T _ (θ a l - l (mean μ (θ a)) • ones μ) = _
    rw [map_sub,map_smul (S.T _),r.fixed]
    rfl
  have hh := v.inner_integral D r strong hN l kill hθ hg
  rw [e.exp.apply_symm_apply] at hh
  rw [hh]
  change (∫ t : ℝ in 0..1, Scalar.segment e S ((fluct.comp θ).flip l) a t) =
    (∫ t : ℝ in 0..1, Scalar.segment e S (θ.flip l) a t) - c
  simp_rw [he]
  rw [intervalIntegral.integral_sub ((Scalar.segment_cont strong _).intervalIntegrable _ _)
    (intervalIntegrable_const),intervalIntegral.integral_const,sub_zero,one_smul]

theorem Velocity.inner_ae (g : G) (hg : mean μ (θ (e.exp.symm g)) ∈ N) :
    ⇑(Scalar.integral e S ((fluct.comp θ).flip l) g) =ᵐ[μ]
      fun ω => l (F.b g ω - mean μ (θ (e.exp.symm g))) := by
  rw [v.inner_centred D r strong hN l kill hθ g hg]
  have he := ones_real (μ := μ) (mean μ (θ (e.exp.symm g))) l
  rw [simple_apply] at he
  simp only [map_sub]
  exact (Lp.coeFn_sub _ _).trans ((F.row_ae l g).sub he)

end Cocycle

end QINilpotent.PaperI.Scaling
