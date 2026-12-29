module

public import QINilpotent.PaperI.BoxReadings.Savings

/-! The path estimates needed for first crossings. They are stated in the original target of the cubic reading. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology Metric
open scoped NNReal ContDiff Pointwise
open Variation

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
variable {Z ι : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {τ : Triple V Z} (f : Flag.Frame τ ι)
variable {Ω : Type*}
variable (M : Family G V Ω) (U : Substitution H)
variable (Q : Set G) {κ σ d C K R : ℝ} {m n j : ℕ}
variable {f M U Q}
variable {ρ : ℝ}

variable [IsIsometricSMul G G]
namespace Record
variable {z : ∀ n : ℕ, Record f M U Q κ σ C n} {l : Ultrafilter ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : L →ₗ[ℝ] Z} {q : L →ₗ[ℝ] E} {α : ℝ}

structure Raw (z : ∀ n : ℕ, Record f M U Q κ σ C n) (q : L →ₗ[ℝ] E) (α : ℝ) : Prop where
  middle : ∀ {w v : List V}, wordPoint H w = wordPoint H v → ∀ᶠ n in atTop, ∀ x : V,
    ‖q (H.truncation.w ((z n).endpt w) x - H.truncation.w ((z n).endpt v) x)‖ ≤
      (z n).r^(2-α) * ‖x‖
  top : ∀ {w v : List V}, wordPoint H w = wordPoint H v → ∀ᶠ n in atTop,
    ‖q (H.truncation.z ((z n).endpt w) - H.truncation.z ((z n).endpt v))‖ ≤ (z n).r^(3-α)
  above : ∀ {a b d : ℚ} {x y z' : V} {w : List V},
    x ∈ f.layer a → y ∈ f.layer b → z' ∈ f.layer d → 2 < a+b+d →
    wordPoint H w = e.exp (H.tensor.T x y z') →
    ∀ᶠ n in atTop, ‖q (H.truncation.z ((z n).endpt w))‖ ≤ (z n).r^(3-α)

def Dominates (_H : Stratified e D i c) (q : L →ₗ[ℝ] E) (p : L →ₗ[ℝ] Z) :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ stratum e i 2, ‖p x‖ ≤ K * ‖q x‖

omit [IsIsometricSMul G G] [FiniteDimensional ℝ V] in
theorem Dominates.vanish (dom : Dominates H q p) (hα : κ * σ < α)
    {v : ℕ → L} (hv : ∀ n, v n ∈ stratum e i 2)
    (h : ∀ᶠ n in atTop, ‖q (v n)‖ ≤ (z n).cost α * K) :
    Tendsto (fun n => (z n).divisor • p (v n)) atTop (𝓝 0) := by
  obtain ⟨A,hA,b⟩ := dom
  have g := (negligible z hα).mul_const (A*K)
  rw [zero_mul] at g
  apply squeeze_zero_norm' _ g
  filter_upwards [h] with n hn
  rw [norm_smul,Real.norm_of_nonneg (z n).divisor_pos.le]
  exact (mul_le_mul_of_nonneg_left ((b _ (hv n)).trans (mul_le_mul_of_nonneg_left hn hA))
    (z n).divisor_pos.le).trans_eq (by ring)

end Record

end QINilpotent.PaperI.Geometry
