module

public import QINilpotent.PaperI.LeastIdeal.Agreement

/-! Right multiplication by a fixed element conjugates every adjusted cocycle. -/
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

noncomputable def post (d : ExpChart H M) (g : H) (x : Ω → M) : Ω → M :=
  fun ω => d.product (x ω,d.exp.symm g)

noncomputable def conjugate (d : ExpChart H M) (g : H) (α : L →ₗ[ℝ] Values M (Hilbert μ)) :=
  (push (d.Ad g⁻¹).toLinearMap).comp α

omit [IsProbabilityMeasure μ] [IsTopologicalGroup H] [FiniteDimensional ℝ M]
    [TopologicalSpace G] [MeasurableSpace Ω] in
theorem post_exp (d : ExpChart H M) (g : H) (x : Ω → M) (ω : Ω) :
    d.exp (post d g x ω) = d.exp (x ω) * g := by simp [post,ExpChart.product]

omit [TopologicalSpace G] in
theorem conjugate_mean (d : ExpChart H M) (g : H) (α : L →ₗ[ℝ] Values M (Hilbert μ)) (a : L) :
    mean μ (conjugate d g α a) = d.Ad g⁻¹ (mean μ (α a)) := mean_push _ _

omit [IsProbabilityMeasure μ] [TopologicalSpace G] in
theorem conjugate_rep (d : ExpChart H M) (g : H) (α : L →ₗ[ℝ] Values M (Hilbert μ)) (a : L) :
    rep (conjugate d g α a) =ᵐ[μ] fun ω => d.Ad g⁻¹ (rep (α a) ω) := rep_push _ _

omit [IsProbabilityMeasure μ] [TopologicalSpace G] [FiniteDimensional ℝ M] in
theorem adjust_post (F : Cocycle μ G d) (x : Ω → M) (h : H) (g : G) (ω : Ω) :
    F.adjust (post d h x) g ω = d.Ad h⁻¹ (F.adjust x g ω) := by
  apply d.exp.injective
  simp only [adjust,change_exp,post_exp,d.exp_Ad]
  group

theorem Twisted.post (s : F.Twisted e x α) (h : H) :
    F.Twisted e (post d h x) (conjugate d h α) := by
  intro a
  refine ((s a).linear (d.Ad h⁻¹).toLinearMap).congr ?_ ?_ (conjugate_rep d h α a).symm
  · exact fun _ => Eventually.of_forall fun _ => (F.adjust_post _ _ _ _).symm
  · exact Eventually.of_forall fun _ => map_zero _

include D

theorem gauge_post {T : Spatial S} (hx : Gauge e T x) (g : H) : Gauge e T (post d g x) := by
  obtain ⟨Q⟩ := split_exists D
  exact hx.product Q (.const _)

omit [TopologicalSpace G] in
theorem Concentrated.conjugate (hN : d.ideal N) (s : Concentrated N α) (h : H) :
    Concentrated N (conjugate d h α) := by
  intro a
  filter_upwards [s a,conjugate_rep d h α a] with ω hw he
  rw [he,conjugate_mean,← map_sub]
  simpa only [one_smul,d.exp.apply_symm_apply] using D.Ad_stable (hN (d.exp.symm h⁻¹)) hw 1

end Cocycle

end QINilpotent.PaperI.Scaling
