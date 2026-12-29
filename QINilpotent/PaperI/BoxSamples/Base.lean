module

public import QINilpotent.PaperI.BoxSamples.Log

/-! Allow both a prescribed ambient base and an additional free shift. Their product still fits the range of the nets. -/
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
    [IsIsometricSMul G G]
variable {A T : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T] {a : ExpChart A T}
    {s : ℕ} {P : CentralFiltration a s} (X : Split P)
    {u : G →* A} (hu : Continuous u) {D₀ : Set A}

def BaseRange {A : Type*} [Group A] (B : Set A) (R : ℝ) (y : A) :=
  ∃ n : ℕ, (n:ℝ) ≤ R^4 ∧ y ∈ B^n

include X hu H in
omit [FiniteDimensional ℝ V] [IsIsometricSMul G G] in
theorem shifted_range (hD : IsCompact D₀) {k : ℝ → ℕ} (hg : Tendsto k atTop atTop) :
    ∀ᶠ R : ℝ in atTop, ∀ y, BaseRange D₀ R y → ∀ b : G, dist 1 b ≤ R^4 →
      ‖a.exp.symm (y * u b)‖ ≤ R^(k R+4) := by
  obtain ⟨j,hj⟩ := base_power X hD
  let m := max j (4*c+2)
  have mp : 0 < m := (show 0 < 4*c+2 by omega).trans_le (le_max_right _ _)
  let f := (e.logHom a u hu).toLinearMap
  have t := (controlled_product (Ω := Unit) P).comp ((controlled_linear (LinearMap.fst ℝ T L)).pair
    (controlled_linear (f.comp (LinearMap.snd ℝ T L))))
  obtain ⟨n,_,hn⟩ := t.size
  filter_upwards [hj,free_log H,eventually_ge_atTop (1:ℝ),
    (tendsto_pow_atTop mp.ne').eventually hn,hg.eventually (eventually_ge_atTop (m*n))]
    with R hy hl hr h hz y hY b hb
  obtain ⟨q,hq,hq'⟩ := hY
  have hd : ‖(a.exp.symm y,e.exp.symm b)‖ ≤ R^m := by
    rw [Prod.norm_def]
    exact max_le ((hy q hq y hq').trans (pow_le_pow_right₀ hr (le_max_left _ _)))
      ((hl b hb).trans (pow_le_pow_right₀ hr (le_max_right _ _)))
  have ht : ‖a.product (a.exp.symm y,f (e.exp.symm b))‖ ≤ (R^m)^n := h () _ hd
  rw [ExpChart.product,a.exp.apply_symm_apply,show a.exp (f (e.exp.symm b)) = u b by
    rw [show f (e.exp.symm b) = e.logHom a u hu (e.exp.symm b) from rfl,
      e.exp_logHom,e.exp.apply_symm_apply],← pow_mul] at ht
  exact ht.trans (pow_le_pow_right₀ hr (hz.trans (Nat.le_add_right _ _)))

end QINilpotent.PaperI.Geometry
