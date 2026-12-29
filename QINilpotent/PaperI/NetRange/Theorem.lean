module

public import QINilpotent.PaperI.NetRange.Fields

/-! Paper I §7, le:nets in the weighted formulation. The action on generators is the only use of freeness here. -/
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
variable {Y B Z : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (j : V →ₗ[ℝ] Y) (π : Y →ₗ[ℝ] V)
    (q₂ : L →ₗ[ℝ] B) (q₃ : L →ₗ[ℝ] Z)
variable {ι : Type*} {τ : Triple V Z} (f : Flag.Frame τ ι)
variable {Ω A T : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T] {a : ExpChart A T}
    {s : ℕ} {P : CentralFiltration a s} (X : Split P)
    {p : Ω → A → Y} {u : G →* A} {κ ε : ℝ} {D₀ : Set A}
    {H j π q₂ q₃} (S : GoodSets μ (Passing H a p u j π q₂ q₃ κ ε))

include X in
theorem GoodSets.bases (hD : IsCompact D₀) :
    ∀ᶠ R : ℝ in atTop, ∀ n : ℕ, (n:ℝ) ≤ R^4 →
      ∀ b ∈ D₀^n, ‖a.exp.symm b‖ ≤ R^(S.n R+4) := by
  obtain ⟨k,hk⟩ := base_power X hD
  filter_upwards [hk,S.grows.eventually (eventually_ge_atTop k),
    eventually_ge_atTop (1:ℝ)] with R hR hn hr n hl b hb
  exact (hR n hl b hb).trans (pow_le_pow_right₀ hr (hn.trans (Nat.le_add_right _ _)))

include X in
theorem GoodSets.weighted [Fintype ι] (hD : IsCompact D₀) (hk : 0 < κ)
    (free : ∀ r t : ℝ, 0 < r → 0 < t → ∃ δ : G →* G, Continuous δ ∧
      ∀ v, δ (H.horizontal.lift v) = H.horizontal.lift (stretch f r t v)) :
    ∃ n : ℝ → ℕ, Tendsto n atTop atTop ∧ ∀ᶠ R : ℝ in atTop,
      ∀ ω ∈ S.good R, ∀ l : ℕ, (l:ℝ) ≤ R^4 → ∀ b ∈ D₀^l,
      ∀ r : ℝ, R ≤ r → r ≤ R^2 → ∀ t : ℝ, 1 ≤ t → t ≤ r^κ →
        WeightedTests H j π q₂ q₃ f (fun w => probe H p u π b w ω) (n R) r t (ε/2) := by
  obtain ⟨n,hn,h⟩ := stretch_count f hk S.grows
  refine ⟨n,hn,?_⟩
  filter_upwards [h,S.bases X hD,eventually_gt_atTop (0:ℝ)] with
    R hf hB hR ω hω l hl b hb r hr hr' t ht ht'
  have rpos := hR.trans_le hr
  have tpos := zero_lt_one.trans_le ht
  obtain ⟨δ,cont,act⟩ := free r t rpos tpos
  exact (S.holds R ω hω b (hB l hl b hb) r hr hr').stretched cont act rpos tpos
    (hf r hr t ht ht')

end QINilpotent.PaperI.Geometry
