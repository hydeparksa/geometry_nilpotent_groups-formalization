module

public import QINilpotent.PaperI.BoxFamily.Transfer

/-! Paper I §8, equation (fixedt). The error in the interpolated approximation has the same gap power. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
variable {Z ι : Type*} [AddCommGroup Z] [Module ℝ Z]
    {τ : Triple V Z} (f : Flag.Frame τ ι)
variable {Ω : Type*}
variable (M : Family G V Ω) {H} (U : Substitution H)
variable {l : Ultrafilter ℕ} {R r : ℕ → ℝ} {ω : ℕ → Ω} {b : ℕ → G}
    {F : G → V} [IsIsometricSMul G G]
variable {f M} {K d : ℝ} {Q : Set G} (hQ : IsCompact Q)
    (models : M.models f H K) (hk : 0 ≤ K) [Fintype ι] (gap : Gap f d)

include models hQ hk gap in
theorem Family.fixed (hgen : ∀ i, H.horizontal.lift (f.e i) ∈ Q) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → ∀ᶠ R : ℝ in atTop,
      ∀ ω b r, M.range R ω b r → ∀ w ∈ Q, ‖M.error f U ω b r t w‖ ≤ C * t^(-d) := by
  obtain ⟨C,hC,est⟩ := Family.transfer U hQ models hk gap
  obtain ⟨B,hB,fit⟩ := fit_bound f H.horizontal hQ hgen
  have bp := zero_lt_one.trans_le hB
  refine ⟨B*C,by positivity,?_⟩
  intro t ht
  have hp := zero_lt_one.trans_le ht
  filter_upwards [est t ht] with R hR ω b r hr w hw
  obtain ⟨A,hA,h⟩ := hR ω b r hr
  rw [mul_assoc]
  exact fit _ _ _ hA (by positivity) h w hw

end QINilpotent.PaperI.Geometry
