module

public import QINilpotent.PaperI.NetLimits.Second
public import QINilpotent.PaperI.NetLimits.Off
public import QINilpotent.PaperI.NetLimits.Samples

/-! The ordinary tests for the cone extension follow from the three finite-scale estimates. -/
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
variable [IsIsometricSMul G G]
variable {I : Type*} {l : Filter I} {r : I → ℝ} {k : I → ℕ} {κ ε : ℝ}
variable {p : I → G → Y} {K : ℝ≥0}
variable {N M : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {d : ExpChart N M} {j' : V →ₗ[ℝ] M} {D' : Dilations N} {m : ℕ}
    {T : Stratified d D' j' m}
    {H j π q₂} (Q : Extension H T Z) (h : AtScales H j π q₂ Q.third l r k κ ε p)
    (hl : ∀ᶠ s in l, LipschitzWith K (π ∘ p s))

include h hl in
theorem AtScales.limits :
    Q.Tests l (fun s => normalFirst D (r s)⁻¹ (π ∘ p s)) := by
  let z s (x : List V) := Q.top (π ∘ p s) (x.map (fun v => r s • v))
  have large := h.large.eventually (eventually_gt_atTop (0:ℝ))
  refine ⟨h.second Q hl,?_,?_⟩
  · intro w w' eq
    have hz : ∀ᶠ s in l, ‖z s w - z s w'‖ ≤ (r s)^(((3:ℕ):ℝ)-ε) := by
      filter_upwards [h.tests,h.fits w,h.fits w',large] with s ht hw hw' hr
      rw [Nat.cast_ofNat]
      exact ht.top.equal _ _ hw hw' (by rw [word_scale H hr,word_scale H hr,eq])
    apply (shrink_test h.large h.gain 3 hz).congr'
    filter_upwards [hl,large] with s hL hr
    rw [Q.normal_top hL (inv_pos.mpr hr),Q.normal_top hL (inv_pos.mpr hr),inv_inv,← smul_sub]
  · intro w y eq hy hk
    have hz : ∀ᶠ s in l, ‖z s w‖ ≤ (r s)^(((3:ℕ):ℝ)-ε) := by
      filter_upwards [h.tests,h.fits w,large] with s ht hw hr
      rw [Nat.cast_ofNat]
      exact ht.top.cubic _ hw (scale_relator H hr eq ⟨hy,hk⟩)
    apply (shrink_test h.large h.gain 3 hz).congr'
    filter_upwards [hl,large] with s hL hr
    rw [Q.normal_top hL (inv_pos.mpr hr),inv_inv]

end QINilpotent.PaperI.Geometry
