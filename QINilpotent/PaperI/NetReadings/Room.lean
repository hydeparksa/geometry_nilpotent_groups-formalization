module

public import QINilpotent.PaperI.NetReadings.Uniform

/-! The spare exponent absorbs the extra word length in the anisotropic tests. -/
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
variable {H j π q₂ q₃} {k : ℕ} {r κ ε : ℝ} {z : List V → Y × L}

theorem scale_room (hr : 1 ≤ r) (hk : κ ≤ ε/20) (hp : 0 ≤ κ)
    {m : ℝ} (hm : m ≤ 3) : (r^(1+κ))^(m-3*ε/4) ≤ r^(m-ε/2) := by
  rw [← Real.rpow_mul (zero_le_one.trans hr)]
  exact Real.rpow_le_rpow_of_exponent_le hr (by nlinarith)

theorem scale_window {R : ℝ} (hR : 1 ≤ R) (hr : R ≤ r) (hu : r ≤ R^2)
    (hk : κ ≤ 1) (hp : 0 ≤ κ) : R ≤ r^(1+κ) ∧ r^(1+κ) ≤ R^4 := by
  have hr' := hR.trans hr
  constructor
  · exact hr.trans (Real.self_le_rpow_of_one_le hr' (by linarith))
  · calc
      _ ≤ r^((2:ℕ):ℝ) := Real.rpow_le_rpow_of_exponent_le hr' (by push_cast; linarith)
      _ = r^2 := Real.rpow_natCast _ _
      _ ≤ (R^2)^2 := pow_le_pow_left₀ (by linarith) hu _
      _ = _ := by ring

theorem PathTests.resize {ρ : ℝ} {n : ℕ} (h : PathTests H j π q₂ q₃ z k ρ ρ (3*ε/4))
    (hr : 1 ≤ r) (hk : κ ≤ ε/20) (hp : 0 ≤ κ) (hn : n ≤ k)
    (hs : ρ = r^(1+κ)) :
    PathTests H j π q₂ q₃ z n ρ r (ε/2) := by
  subst ρ
  have b := fun {m : ℝ} (hm : m ≤ 3) => scale_room hr hk hp hm
  exact ⟨fun w hw => (h.off w ⟨hw.1.trans hn,hw.2⟩).trans (b (by norm_num)),
    h.first.mono hn le_rfl (b (by norm_num)),h.second.mono hn le_rfl (b (by norm_num)),
    h.top.mono hn le_rfl (b le_rfl)⟩

end QINilpotent.PaperI.Geometry
