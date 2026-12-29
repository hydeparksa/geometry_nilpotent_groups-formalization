module

public import QINilpotent.PaperI.BoxNets.Admissible

/-! Identify the two required outputs of any admissible probe with the readings of the original path. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric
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

namespace Record
variable {Y B E : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j₀ : V →ₗ[ℝ] Y} {π : Y →ₗ[ℝ] V} {q₂ : L →ₗ[ℝ] B} {q₃ : L →ₗ[ℝ] E}
    {α : ℝ} {a : List V → Y × L} {k : ℕ} {w v : List V}
    {z : Record f M U Q κ σ C n}

structure Probe (z : Record f M U Q κ σ C n) (j : V →ₗ[ℝ] Y) (π : Y →ₗ[ℝ] V)
    (q₂ : L →ₗ[ℝ] B) (q₃ : L →ₗ[ℝ] E) (k : ℕ) (α : ℝ) (a : List V → Y × L) : Prop where
  read : ∀ w, (a (z.letters w)).2 = e.exp.symm (z.endpt w)
  tests : PathTests H j π q₂ q₃ a k (z.r^(1+κ)) z.r α

variable (h : Probe z j₀ π q₂ q₃ k α a)
include h

theorem Probe.action (w : List V) (x : V) :
    (secondRead H q₂ q₃ Y (a (z.letters w))).2 x = q₃ (H.truncation.w (z.endpt w) x) := by
  change q₃ (H.second (a (z.letters w)).2 x) = _
  rw [h.read]
  rfl

theorem Probe.cubic (w : List V) :
    topRead H q₃ Y (a (z.letters w)) = q₃ (H.truncation.z (z.endpt w)) := by
  change q₃ (H.layer 2 (a (z.letters w)).2) = _
  rw [h.read]
  rfl

theorem Probe.middle (hw : Fits k (z.r^(1+κ)) (z.letters w))
    (hv : Fits k (z.r^(1+κ)) (z.letters v)) (he : wordPoint H w = wordPoint H v) (x : V) :
    ‖q₃ (H.truncation.w (z.endpt w) x - H.truncation.w (z.endpt v) x)‖ ≤ z.r^(2-α) * ‖x‖ := by
  have g := h.tests.second.equal _ _ hw hv (by rw [z.point,z.point,he])
  rw [Prod.norm_def] at g
  rw [map_sub,← h.action,← h.action]
  exact (((secondRead H q₂ q₃ Y (a (z.letters w)) -
    secondRead H q₂ q₃ Y (a (z.letters v))).2).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (max_le_iff.mp g).2 (norm_nonneg x))

end Record

end QINilpotent.PaperI.Geometry
