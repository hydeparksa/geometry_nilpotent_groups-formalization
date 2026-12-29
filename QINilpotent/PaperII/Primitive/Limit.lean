module

public import QINilpotent.PaperII.Primitive.Bounds

/-! Take a common pointwise limit. Equicontinuity on balls
passes to the limit along any ultrafilter. -/
@[expose] public section
namespace QINilpotent.PaperII.Primitive
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial
open QINilpotent.PaperII.Fibres Graph PlaneCR Complex
open scoped RealInnerProductSpace InnerProduct
open Plane

variable {p q f g h : ℂ → ℂ} {a b χ : ℂ → ℝ} {x y z u v : ℂ} {s : Set ℂ}
    {A : ℂ → ℂ →L[ℝ] ℂ} {φ : ContDiffBump (0 : ℂ)} {r t : ℝ} {k l : ℝ≥0}

variable {f : ℕ → ℂ → ℂ}

theorem point (b : ∀ R, ∃ C : ℝ≥0, ∀ n, LipschitzOnWith C (f n) (closedBall 0 R))
    (h : ∀ n, f n 0 = 0) (U : Ultrafilter ℕ) (x : ℂ) :
    ∃ z, Tendsto (fun n => f n x) (↑U : Filter ℕ) (𝓝 z) := by
  obtain ⟨C,c⟩ := b ‖x‖
  have a : closedBall (0 : ℂ) (C * ‖x‖) ∈ Ultrafilter.map (fun n => f n x) U := by
    rw [Ultrafilter.mem_map,← Ultrafilter.mem_coe]
    apply mem_of_superset univ_mem
    intro n _
    have t := (c n).dist_le_mul x (by simp) 0 (by simp)
    simpa [mem_closedBall,h] using t
  obtain ⟨z,_,e⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ a
  exact ⟨z,by rwa [Ultrafilter.coe_map] at e⟩

theorem limit (b : ∀ R, ∃ C : ℝ≥0, ∀ n, LipschitzOnWith C (f n) (closedBall 0 R))
    (h : ∀ n, f n 0 = 0) (U : Ultrafilter ℕ) :
    ∃ F : ℂ → ℂ, LocallyLipschitz F ∧ ∀ x, Tendsto (fun n => f n x) (↑U : Filter ℕ) (𝓝 (F x)) := by
  choose F l using point b h U
  refine ⟨F,?_,l⟩
  intro z
  obtain ⟨C,c⟩ := b (‖z‖+1)
  have m : z ∈ ball (0 : ℂ) (‖z‖+1) := by simp
  refine ⟨C,closedBall 0 (‖z‖+1),mem_of_superset (isOpen_ball.mem_nhds m) ball_subset_closedBall,?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  exact le_of_tendsto ((l x).dist (l y)) (.of_forall fun n => (c n).dist_le_mul x hx y hy)

end QINilpotent.PaperII.Primitive
