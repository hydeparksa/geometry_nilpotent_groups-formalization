module

public import QINilpotent.PaperI.BoxObstruction.Motion

/-! No sequence of first crossings can pass the three limiting path tests. This is the compactness contradiction in the proof of pr:boxes. -/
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
variable {z : ∀ n : ℕ, Record f M U Q κ σ C n} {l : Ultrafilter ℕ} {u : G → V}
    {B : V ≃ₗ[ℝ] V} [Fintype ι]

theorem impossible [FiniteDimensional ℝ Z] (hl : (l : Filter ℕ) ≤ atTop)
    (q : Box f U Q) (gap : Gap f d) (hs : σ ≤ d) (hk : κ ≤ 1/5)
    (models : M.models f H K) {p : L →ₗ[ℝ] Z} (hq : Realises H τ p) (test : Passes z l p) :
    False := by
  have he : σ ≤ 1 := (hs.trans gap.half).trans (by norm_num)
  obtain ⟨B,hB,b⟩ := block_limit z hl models
  obtain ⟨u,h⟩ := q.pointwise z hl he
  let m := h.motion hl q he hk (B := B) (fun v => b (tendsto_const_nhds (x := v)))
  obtain ⟨Y,W,hw⟩ := m.limits
  obtain ⟨P,hP⟩ := projection_limit U f p hq (fun n => (z n).range.rpos)
    (fun n => (z n).tpos) (ratio_large z)
  have idB : ∀ v, ((clean f).comp B.toLinearMap) v = clean f (B v) := fun _ => rfl
  obtain ⟨y,a,sys⟩ := hw.system hl hP test idB
  obtain ⟨hy,ha⟩ := system_continuous H (h.continuous hl q he hk) sys
  obtain ⟨A,hA⟩ := h.linear hl q gap hs hk hB hy ha sys
  exact h.obstruction hl q gap hs hk hB hA
    (hw.infinitesimal hl hP test idB hq (fun n => (z n).block) hA)

end Record

end QINilpotent.PaperI.Geometry
