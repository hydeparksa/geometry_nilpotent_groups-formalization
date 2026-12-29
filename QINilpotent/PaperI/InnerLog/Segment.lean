module

public import QINilpotent.PaperI.InnerLog.Increment

/-! Integrating along one inner direction uses a separate almost-everywhere identity at each time. -/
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

include v r D hN kill hθ ha

omit r kill in
theorem Velocity.inner_log (s : ℝ) : ∀ᵐ ω ∂μ, F.b (e.exp (s • a)) ω ∈ N := by
  apply v.log_mem D hN
  have hh : mean μ (θ (s • a)) ∈ N := by rw [map_smul,map_smul]; exact N.smul_mem s ha
  filter_upwards [hθ (s • a)] with ω hw
  simpa only [sub_add_cancel] using N.add_mem hw hh

theorem Velocity.inner_line (s : ℝ) :
    HasDerivAt (fun t : ℝ => F.row l (e.exp (t • a)))
      (S.T (e.exp (s • a)) (θ a l)) s := by
  have hh := (S.T (e.exp (s • a))).hasFDerivAt.comp_hasDerivAt 0 (v.origin a l)
  have he (t : ℝ) := r.inner_increment D hN l kill _ _ (v.inner_log D hN hθ ha s)
    (v.inner_log D hN hθ ha t)
  rw [hasDerivAt_iff_tendsto_slope_zero] at hh ⊢
  simpa only [Function.comp_def,zero_add,zero_smul,e.zero,F.row_one,map_zero,sub_zero,
    e.line,he,add_sub_cancel_left] using hh

include strong in
theorem Velocity.inner_integral : F.row l (e.exp a) = Scalar.integral e S (θ.flip l) (e.exp a) := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => v.inner_line D r hN l kill hθ ha s)
    ((Scalar.segment_cont (α := θ.flip l) strong a).intervalIntegrable 0 1)
  rw [one_smul,zero_smul,e.zero,F.row_one,sub_zero] at he
  rw [Scalar.integral,e.exp.symm_apply_apply]
  exact he.symm

end Cocycle

end QINilpotent.PaperI.Scaling
