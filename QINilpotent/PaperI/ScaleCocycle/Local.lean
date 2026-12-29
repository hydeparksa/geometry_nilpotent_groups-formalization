module

public import QINilpotent.PaperI.ScaleCocycle.Positive

/-! An automatic local bound. No uniformity in the endpoint is assumed. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ENNReal Pointwise

variable {Ω G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ExpChart H M}

namespace Cocycle
variable (F : Cocycle μ G d)
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ M]
    [TopologicalSpace G] [IsTopologicalGroup G] {p : ℝ≥0∞}
variable {m : ℕ} {D : CentralFiltration d m} (Q : Split D)

include Q in
theorem product_poly : PolynomialMap d.product := by
  have hh : d.product = fun p : M × M => Q.prod 1 p.1 p.2 := by
    funext p
    simpa only [Split.dil_one] using (Q.prod_scale one_ne_zero p.1 p.2).symm
  rw [hh]
  exact Q.poly_prod (.const _) (.linear (LinearMap.fst ℝ M M)) (.linear (LinearMap.snd ℝ M M))

variable [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] (j : F.Joint)

include Q j in
theorem local_one (hp : 1 ≤ p) (ht : p ≠ ∞) :
    ∃ B, ∀ᶠ h in 𝓝 (1 : G), lpNorm (F.b h) p μ ≤ B := by
  have pr : PolynomialMap (fun x : M × M => d.product (-x.1,x.2)) :=
    (product_poly Q).comp ((PolynomialMap.linear (LinearMap.fst ℝ M M)).neg.pair
      (PolynomialMap.linear (LinearMap.snd ℝ M M)))
  obtain ⟨q,hq,tq,bq⟩ := two_bound μ pr hp ht
  obtain ⟨R,hR⟩ := difference_bound _ (F.norm_measurable j hq tq)
  obtain ⟨B,hB⟩ := bq R
  refine ⟨B,?_⟩
  filter_upwards [hR] with h hh
  obtain ⟨g,hg,hk⟩ := hh
  rw [← lp_shift _ (F.moments h) (F.mp g),lp_ae _ (F.reduce g h)]
  exact hB _ _ (F.moments g) (F.moments (g*h)) hg hk

include Q j in
theorem local_at (g : G) (hp : 1 ≤ p) (ht : p ≠ ∞) :
    ∃ B, ∀ᶠ h in 𝓝 g, lpNorm (F.b h) p μ ≤ B := by
  obtain ⟨q,hq,tq,bq⟩ := two_bound μ (product_poly Q) hp ht
  obtain ⟨R,hR⟩ := F.local_one Q j hq tq
  obtain ⟨B,hB⟩ := bq (max (lpNorm (F.b g) q μ) R)
  have he : Tendsto (fun h => g⁻¹*h) (𝓝 g) (𝓝 1) := by
    simpa only [Pi.mul_apply,inv_mul_cancel] using! ((continuous_const (y := g⁻¹)).mul continuous_id').tendsto g
  refine ⟨B,?_⟩
  filter_upwards [he.eventually hR] with h hh
  have rule := F.rule g (g⁻¹*h)
  rw [mul_inv_cancel_left] at rule
  rw [lp_ae p rule]
  apply hB _ _ (F.moments g) ((F.moments _).shift (F.mp g)) (le_max_left _ _)
  rw [lp_shift _ (F.moments _) (F.mp g)]
  exact le_max_of_le_right hh

end Cocycle

end QINilpotent.PaperI.Scaling
