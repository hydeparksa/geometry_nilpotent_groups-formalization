module

public import QINilpotent.PaperII.LastLowering.Model

/-! Differentiating a horizontal one-parameter subgroup gives the derivation on bracket words. -/
@[expose] public section
namespace QINilpotent.PaperII.LastLowering
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open WallSpectrum DoubleWall Edge WallVolume WallClass LastCut
open scoped Submodule

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}
    {b : Volume H μ α 2}
    {U R₀ : V →L[ℝ] V}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {z z' : W}

namespace Model
variable (m : Model H W)

noncomputable def infinitesimal (X : V →L[ℝ] V) : Module.End ℝ L :=
  m.map.conj (m.ρ.d X).toLinearMap

theorem derivative (h : X ∈ alg (fullGroup H.horizontal)) (u : L) :
    HasDerivAt (fun t => extend H (flow X t) u) (m.infinitesimal X u) 0 := by
  have v := m.map.toLinearMap.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
    (Detection.vector_deriv m.ρ X (m.map.symm u))
  refine v.congr_of_eventuallyEq (.of_forall fun t => ?_)
  exact (congrArg (extend H (flow X t)) (m.map.apply_symm_apply u).symm).trans
    (m.intertwine ((closed_full H).line h t) _)

theorem first (h : X ∈ alg (fullGroup H.horizontal)) (x : V) :
    m.infinitesimal X (i x) = i (X x) := by
  have v := i.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (flow_vector X 0 x)
  rw [flow_unit] at v
  exact (m.derivative h _).unique (v.congr_of_eventuallyEq
    (.of_forall fun t => (extend_flow H h t).first x))

theorem bracket (h : X ∈ alg (fullGroup H.horizontal)) (x : V) (u : L) :
    m.infinitesimal X (e.ad (i x) u) =
      e.ad (i (X x)) u + e.ad (i x) (m.infinitesimal X u) := by
  have v := (e.ad.hasFDerivAt.comp_hasDerivAt 0 (m.derivative h (i x))).clm_apply
    (m.derivative h u)
  have f (t : ℝ) : extend H (flow X t) (e.ad (i x) u) =
      e.ad (extend H (flow X t) (i x)) (extend H (flow X t) u) := by
    have l := extend_flow H h t
    rw [show extend H (flow X t) (i x) = i (flow X t x) from l.first x]
    exact l.generator x u
  have d := (m.derivative h _).unique (v.congr_of_eventuallyEq (.of_forall f))
  simpa only [m.first h,Function.comp_apply,flow_unit,extend_one,one_apply_eq_self] using d

end Model

end QINilpotent.PaperII.LastLowering
