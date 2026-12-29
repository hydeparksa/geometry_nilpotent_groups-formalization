module

public import QINilpotent.PaperI.BoxNets.Probe

/-! A heavy triple is already an exact cubic relator after stretching. Its weight is unchanged by the diagonal substitution. -/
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
variable (h : Probe z j₀ π q₂ q₃ k α a)
include h

theorem Probe.top (hw : Fits k (z.r^(1+κ)) (z.letters w))
    (hv : Fits k (z.r^(1+κ)) (z.letters v)) (he : wordPoint H w = wordPoint H v) :
    ‖q₃ (H.truncation.z (z.endpt w) - H.truncation.z (z.endpt v))‖ ≤ z.r^(3-α) := by
  rw [map_sub,← h.cubic,← h.cubic]
  exact h.tests.top.equal _ _ hw hv (by rw [z.point,z.point,he])

theorem Probe.above (hw : Fits k (z.r^(1+κ)) (z.letters w))
    (kill : ∀ x y v, τ.T x y v = 0 → q₃ (H.tensor.T x y v) = 0)
    {r s d : ℚ} {x y u : V} (hx : x ∈ f.layer r) (hy : y ∈ f.layer s)
    (hu : u ∈ f.layer d) (gt : 2 < r+s+d) (he : wordPoint H w = e.exp (H.tensor.T x y u)) :
    ‖q₃ (H.truncation.z (z.endpt w))‖ ≤ z.r^(3-α) := by
  rw [← h.cubic]
  refine h.tests.top.cubic _ hw ?_
  rw [z.point,he,Variation.map_pure,e.exp.symm_apply_apply]
  refine ⟨pure_mem H _ _ _,kill _ _ _ ?_⟩
  rw [stretch_layer f hx,stretch_layer f hy,stretch_layer f hu]
  simp only [map_smul,LinearMap.smul_apply,f.above_two hx hy hu gt,smul_zero]

end Record

end QINilpotent.PaperI.Geometry
