module

public import QINilpotent.Common.JetBound
public import QINilpotent.PaperII.Mean.Smooth

/-! Fixed-scale estimates for the logarithmic mean in space and time.
The constants are uniform on compact parameter sets and depend on the
input map only through a bound for its image on the window of integration. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak
open scoped ContDiff
namespace Mollifier
open Profile

universe u

variable {G V : Type*} {L : Type u} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    (φ : Mollifier e μ) (H : Stratified e D i c) {F : G → G} {r s : ℝ}
    {U : Set (ℝ × L)} {K : Set G}

def window (D : Dilations G) (U : Set (ℝ × L)) (K : Set G) : Prop :=
  ∀ p ∈ U, ∀ᶠ q in 𝓝 p, ∀ y ∉ K, φ.weight D (Real.exp q.1) (e.exp q.2) y = 0

omit [BorelSpace G] [IsHaarMeasure μ] in
include H in
theorem exists_window (hU : IsCompact U) :
    ∃ K : Set G, IsCompact K ∧ φ.window D U K := by
  obtain ⟨R,hR⟩ := hU.isBounded.subset_ball 0
  obtain ⟨K,hK,hs⟩ := φ.support_window H (isCompact_closedBall 0 R)
  exact ⟨K,hK,fun p hp => eventually_of_mem (isOpen_ball.mem_nhds (hR hp))
    (fun q hq => hs q (ball_subset_closedBall hq))⟩

omit [BorelSpace G] [IsHaarMeasure μ] [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem window_approximation (hw : φ.window D U K) {p : ℝ × L} (hp : p ∈ U)
    (F : G → G) (n : ℕ) :
    φ.approximation D F n =ᶠ[𝓝 p] Profile.iterate μ K (φ.core D) (data e F) n := by
  filter_upwards [hw p hp] with q hq
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [approximation_succ,Profile.iterate,← ih]
    exact φ.step_eq D F hq

variable {T : Type u} [NormedAddCommGroup T] [NormedSpace ℝ T] {J : (ℝ × L → L) → ℝ × L → T}

theorem jet_estimates (hj : IsJet (ℝ × L) L J) (hw : φ.window D U K)
    (hK : IsCompact K) (hU : IsCompact U) {A : Set G} (hA : IsCompact A) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ p ∈ U, ∀ F : G → G, Continuous F → MapsTo F K A →
      ‖J (φ.centred H F) p‖ ≤ B ∧ ∀ R : G → G, Continuous R → MapsTo R K A →
        dist (J (φ.centred H F) p) (J (φ.centred H R) p) ≤
          C * ∫ y in K, dist (e.exp.symm (F y)) (e.exp.symm (R y)) ∂μ := by
  let S := (e.exp.symm '' K) ×ˢ (e.exp.symm '' A)
  have hc : IsCompact S := (hK.image e.exp.symm.continuous).prod (hA.image e.exp.symm.continuous)
  have mem {F : G → G} (h : MapsTo F K A) : MapsTo (data e F) K S :=
    fun y hy => ⟨mem_image_of_mem _ hy,mem_image_of_mem _ (h hy)⟩
  have eq {p : ℝ × L} (hp : p ∈ U) {F : G → G} (hf : Continuous F) :
      J (φ.centred H F) p = J (Profile.iterate μ K (φ.core D) (data e F) c) p := by
    rw [φ.centred_eq H hf]
    exact (hj.congr (φ.window_approximation hw hp F c)).eq_of_nhds
  obtain ⟨B,C,hB,hC,bd⟩ := Profile.jet_estimates μ hK hU hc (φ.smooth_core H) hj c
  refine ⟨B,C,hB,hC,fun p hp F cf mf => ?_⟩
  rw [eq hp cf]
  have est := bd p hp _ (continuous_data e cf) (mem mf)
  refine ⟨est.1,fun R cr mr => ?_⟩
  rw [eq hp cr]
  simpa only [data,Prod.dist_eq, dist_self,max_eq_right dist_nonneg] using
    est.2 _ (continuous_data e cr) (mem mr)

end Mollifier
end QINilpotent.PaperII
