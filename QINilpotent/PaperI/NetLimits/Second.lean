module

public import QINilpotent.PaperI.NetLimits.Along

/-! Equal free endpoints give equality of limiting actions on every horizontal vector. -/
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
theorem AtScales.second (w w' : List V) (eq : wordPoint H w = wordPoint H w') (v : V) :
    Tendsto (fun s => Q.pair (normalFirst D (r s)⁻¹ (π ∘ p s)) w v -
      Q.pair (normalFirst D (r s)⁻¹ (π ∘ p s)) w' v) l (𝓝 0) := by
  let z s (x : List V) := secondRead H q₂ Q.third Y
    (samplePath H π (p s) (x.map (fun v => r s • v)))
  have hz : ∀ᶠ s in l, ‖z s w - z s w'‖ ≤ (r s)^(((2:ℕ):ℝ)-ε) := by
    filter_upwards [h.tests,h.fits w,h.fits w',h.large.eventually (eventually_gt_atTop (0:ℝ))]
      with s ht hw hw' hr
    rw [Nat.cast_ofNat]
    exact ht.second.equal _ _ hw hw' (by rw [word_scale H hr,word_scale H hr,eq])
  let ev : B × (V →L[ℝ] Z) → Z := fun x => x.2 v
  have hc : Continuous ev := continuous_snd.clm_apply continuous_const
  have lim := (hc.tendsto 0).comp (shrink_test h.large h.gain 2 hz)
  change Tendsto _ _ (𝓝 (ev 0))
  apply lim.congr'
  filter_upwards [hl,h.large.eventually (eventually_gt_atTop (0:ℝ))] with s hL hr
  rw [Q.normal_pair hL (inv_pos.mpr hr),Q.normal_pair hL (inv_pos.mpr hr),inv_inv,← smul_sub]
  rfl

end QINilpotent.PaperI.Geometry
