module

public import QINilpotent.PaperII.Path.Drop

/-! Differentiate a commuting pair along an automorphism
flow. The centraliser of a stable subspace is stable as well. -/
@[expose] public section
namespace QINilpotent.PaperII.Path
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Edge

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β η δ γ : T →ₗ[ℝ] ℝ} {J I S R : Set (T →ₗ[ℝ] ℝ)}
    {x y z : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}

def Commutes (e : ExpChart G L) (i : V →ₗ[ℝ] L) (E : Submodule ℝ V) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, e.ad (i x) (i y) = 0

noncomputable def central (e : ExpChart G L) (i : V →ₗ[ℝ] L) (x : V) : Submodule ℝ V :=
  LinearMap.ker ((e.ad (i x)).toLinearMap.comp i)

noncomputable def centraliser (e : ExpChart G L) (i : V →ₗ[ℝ] L) (E : Submodule ℝ V) : Submodule ℝ V :=
  ⨅ y : E, central e i y.val

theorem derivative (m : X ∈ alg (fullGroup H.horizontal)) (f : e.ad (i x) (i y) = 0) :
    e.ad (i (X x)) (i y) + e.ad (i x) (i (X y)) = 0 := by
  have v (z : V) : HasDerivAt (fun t => i (flow X t z)) (i (X z)) 0 := by
    have d := i.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (flow_vector X 0 z)
    rw [flow_zero] at d
    exact d
  have d := (e.ad.hasFDerivAt.comp_hasDerivAt 0 (v x)).clm_apply (v y)
  have g : (fun t => e.ad (i (flow X t x)) (i (flow X t y))) = fun _ => 0 :=
    funext fun t => Graph.commute_image ((closed_full H).line m t) f
  simp only [Function.comp_def,flow_zero,ContinuousLinearMap.id_apply] at d
  rw [g] at d
  exact d.unique (hasDerivAt_const _ _)

theorem central_stable (m : X ∈ alg (fullGroup H.horizontal)) (p : X ∈ preserving E) :
    X ∈ preserving (centraliser e i E) := by
  intro x h
  have z (y : V) (b : y ∈ E) : e.ad (i y) (i x) = 0 :=
    (Submodule.mem_iInf _).mp h ⟨y,b⟩
  apply (Submodule.mem_iInf _).mpr
  intro y
  have d := derivative m (z y.val y.property)
  rw [z _ (p _ y.property),zero_add] at d
  exact d

theorem from_top (g : Generated (fullGroup H.horizontal) Y μ) (j : J ⊆ nodes (fullGroup H.horizontal) Y)
    (h : ∀ x ∈ hSpace T μ, piece μ J ≤ central e i x) : Commutes e i (piece μ J) := by
  have t : piece μ J ≤ centraliser e i (piece μ J) := by
    apply g.minimal j
    · intro x b
      refine (Submodule.mem_iInf _).mpr fun y => ?_
      change e.ad (i y.val) (i x) = 0
      have l : e.ad (i x) (i y.val) = 0 := h _ b y.property
      rw [ExpChart.ad_skew H.smooth,l,neg_zero]
    intro α a X m
    exact central_stable m.1 (preserves (AddSubmonoid.subset_closure a) m)
  exact fun x a y b => (Submodule.mem_iInf _).mp (t b) ⟨x,a⟩

end QINilpotent.PaperII.Path
