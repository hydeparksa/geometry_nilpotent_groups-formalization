module

public import QINilpotent.PaperI.BoxFamily.Limits

/-! Pointwise compactness at ordinary scale, with convergence at moving inputs. -/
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

omit [IsTopologicalGroup G] in
theorem Family.ordinary_limit (D : Dilations G) (ω : ℕ → Ω) (b : ℕ → G)
    (hr : ∀ᶠ n in (l : Filter ℕ), 0 < r n) :
    ∃ F : G → V, F 1 = 0 ∧ LipschitzWith M.K F ∧
      ∀ x, Tendsto (fun n => M.ordinary D (ω n) (b n) (r n) x) (l : Filter ℕ) (𝓝 (F x)) := by
  let g n := M.ordinary D (ω n) (b n) (r n)
  have bd (x y : G) : ∀ᶠ n in (l : Filter ℕ), dist (g n x) (g n y) ≤ M.K * dist x y :=
    hr.mono fun _ h => (M.ordinary_lip D _ _ h).dist_le_mul x y
  have point (x : G) : ∃ z, Tendsto (fun n => g n x) (l : Filter ℕ) (𝓝 z) := by
    have mem : ∀ᶠ n in (l : Filter ℕ), g n x ∈ closedBall (0:V) (M.K * dist x 1) := by
      filter_upwards [bd x 1] with n hn
      rwa [show g n 1 = 0 from M.ordinary_one _ _ _ _] at hn
    obtain ⟨z,_,hz⟩ := (isCompact_closedBall (0:V) _).ultrafilter_le_nhds'
      (l.map (fun n => g n x)) mem
    exact ⟨z,hz⟩
  choose F h using point
  exact ⟨F,tendsto_nhds_unique_of_eventuallyEq (h 1) tendsto_const_nhds
    (Eventually.of_forall fun _ => M.ordinary_one _ _ _ _),
    LipschitzWith.of_dist_le_mul fun x y => le_of_tendsto ((h x).dist (h y)) (bd x y),h⟩

omit [IsTopologicalGroup G] [FiniteDimensional ℝ V] [IsIsometricSMul G G] [NormedSpace ℝ V] [Group G] in
theorem moving_limit {I : Type*} {p : Filter I} {x : I → G} {y : G} {g : I → G → V} {v : V}
    {K : ℝ≥0} (hl : ∀ᶠ s in p, LipschitzWith K (g s))
    (lim : Tendsto (fun s => g s y) p (𝓝 v)) (h : Tendsto x p (𝓝 y)) :
    Tendsto (fun s => g s (x s)) p (𝓝 v) := by
  have hx := (h.dist (tendsto_const_nhds (x := y))).const_mul (K:ℝ)
  rw [dist_self,mul_zero] at hx
  have eq := squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (hl.mono fun s hs => hs.dist_le_mul (x s) y) hx
  exact lim.congr_dist (by simpa only [dist_comm] using eq)

end QINilpotent.PaperI.Geometry
