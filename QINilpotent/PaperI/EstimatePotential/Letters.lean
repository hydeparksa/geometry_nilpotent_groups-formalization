module

public import QINilpotent.PaperI.EstimatePotential.Profile
public import QINilpotent.PaperI.EstimateWeight.Free
public import QINilpotent.PaperI.ListLetters.Law
public import QINilpotent.PaperI.AreaLetter.Profile

/-! Weighted list dilations coincide with integral graded dilations
after changing the base. Agreement on the letters suffices. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap

namespace Potential
open Transfer Areas Mark

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    {ι : Type*} [Fintype ι] {w : ι → ℕ} {a : ι → ℝ}
    (H : Stratified e δ i c) (A : GradedScale e) (v : Basis ι ℝ V)
    (eig : ∀ j r, A.act r (i (v j)) = r^w j • i (v j))
    {σ : DyadicLaw G} (l : Transfer.Letters σ e (i ∘ v) a)
    {t : ℝ} (weights : ∀ j, a j = t * w j)

include H eig l weights

theorem act (n : ℕ) : σ.act n = A.hom (((2:ℝ)^t)^n) := by
  let S := (σ.act n).eqLocus (A.hom (((2:ℝ)^t)^n))
  have letter (j : ι) : i (v j) ∈ e.directions S := by
    apply ExpChart.mem_directions
    intro r
    change σ.act n (e.exp (r • (i ∘ v) j)) = A.hom _ (e.exp _)
    rw [← σ.linear_exp,map_smul,l.natural,Function.comp_apply,A.hom_exp,map_smul (A.act _),eig,
      weights,Real.rpow_mul_natCast (by positivity),← Real.rpow_natCast_mul (by norm_num),
      mul_comm (n : ℝ),Real.rpow_mul_natCast (by norm_num)]
  have first (x : V) : i x ∈ e.directions S := by
    rw [← v.sum_repr x, _root_.map_sum]
    exact Submodule.sum_mem _ (fun j _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (letter j))
  have full : S = ⊤ := ExpChart.top_of_directions H.central.smooth
    (H.eq_top first (fun x _ hy => ExpChart.ad_directions H.central.smooth (first x) hy))
  exact MonoidHom.ext ((S.eq_top_iff').mp full)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace G] [BorelSpace G] (ρ : Measure G) [IsFiniteMeasureOnCompacts ρ]
    {f : G → Hilbert μ} (hf : Continuous f)

theorem sample_eq : Areas.paired (e := e) ρ (sample σ f) (sample_cont σ hf) =
    profile ρ A ((2:ℝ)^t) hf := by
  funext n
  apply LinearMap.ext
  intro φ
  change (∫ g, φ.val g • f (σ.act n g) ∂ρ) = ∫ g, φ.val g • f (A.hom _ g) ∂ρ
  rw [act H A v eig l weights]

end Potential

end QINilpotent.PaperI.Estimates
