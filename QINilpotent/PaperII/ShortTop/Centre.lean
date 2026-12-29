module

public import QINilpotent.PaperII.ShortTop.Line

/-! The central operators are scalar on the generating real line. The derived algebra consequently has the same invariant subspaces as the full Lie algebra. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Variation MatrixGroup Orbit Retract Adapted Roots
open QINilpotent.PaperII.Span Strings Diagram Parabolic
open Stratified Admissible Flow
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {M : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X W : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {Y : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {P Q : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}

theorem simple (p : Generated M Y μ) (l : finrank ℝ (hSpace T μ) = 1) :
    Graph.Simple M ⊤ := by
  rw [← p.spans]
  exact Span.simple p.toChamber l

theorem scalar (p : Generated M Y μ) (l : finrank ℝ (hSpace T μ) = 1)
    (a : X ∈ centre (alg M)) : ∃ t : ℝ, X = t • 1 := by
  have b := (mem_centre (closed_alg p.closed) (stable_alg p.closed p.polar)).mp a
  obtain ⟨x,m,n⟩ := mem_weights.mp p.highest.occurs
  have v : X x ∈ hSpace T μ := by
    refine mem_hSpace.mpr (fun Z => ?_)
    have e := apply_br (b.2 _ (p.torus.le Z.property)) x
    change X (Z.val x) = Z.val (X x) + 0 at e
    rw [add_zero,mem_hSpace.mp m Z,map_smul] at e
    exact e.symm
  obtain ⟨t,h⟩ := Submodule.mem_span_singleton.mp ((line_eq m n l).le v)
  let F := LinearMap.ker (X.toLinearMap - t • (LinearMap.id : End ℝ V))
  have k (z : V) : z ∈ F ↔ X z = t • z := sub_eq_zero
  have d : alg M ≤ preserving F := by
    intro W w z hz
    rw [k,apply_br (b.2 W w),(k z).mp hz,map_smul]
    exact add_zero _
  have g : cyclic M (ℝ ∙ x) ≤ F := by
    have r := (Submodule.span_singleton_le_iff_mem x F).mpr ((k x).mpr h.symm)
    exact cyclic_le (fun _ q _ j => preserves_principal p.closed d q _ (r j))
  exact ⟨t,ContinuousLinearMap.ext fun y => (k y).mp
    (g ((simple p l).generates x Submodule.mem_top n Submodule.mem_top))⟩

theorem real_simple (p : Generated M Y μ) (l : finrank ℝ (hSpace T μ) = 1)
    (h : alg M ≤ preserving E) (m : x ∈ E) (n : x ≠ 0) : E = ⊤ := by
  have r := (Submodule.span_singleton_le_iff_mem x E).mpr m
  have g : cyclic M (ℝ ∙ x) ≤ E :=
    cyclic_le fun _ q _ j => preserves_principal p.closed h q _ (r j)
  exact top_unique (((simple p l).generates x Submodule.mem_top n).trans g)

end QINilpotent.PaperII.Short
