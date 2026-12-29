module

public import QINilpotent.PaperII.SymplecticWedge.Volumes

/-! The elementary transvections on a two-term string. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A : V →L[ℝ] V} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {J I : Set (T →ₗ[ℝ] ℝ)}
    {P Q R : V →L[ℝ] V}

theorem flow_short (h : X x = y) (k : X y = 0) (t : ℝ) :
    flow X t x = x + t • y := by
  let f (s : ℝ) := flow X (-s) (x + s • y)
  have d (s : ℝ) : HasDerivAt f 0 s := by
    have l : HasDerivAt (fun r : ℝ => x + r • y) y s := by
      simpa using ((hasDerivAt_id' s).smul_const y).const_add x
    have w := (flow_reverse X s).clm_apply l
    rw [neg_apply,ContinuousLinearMap.comp_apply,map_add X,h,map_smul X,k,smul_zero,
      add_zero,neg_add_cancel] at w
    exact w
  have v := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
    (fun s => (d s).deriv) 0 t
  simp only [f,neg_zero,flow_zero,ContinuousLinearMap.id_apply,zero_smul,add_zero] at v
  exact (congrArg (flow X t) v).trans (flow_inverse X t _)

theorem flow_first (H : Stratified e D i c) (h : X ∈ alg (fullGroup H.horizontal))
    (t : ℝ) (x : V) : extend H (flow X t) (i x) = i (flow X t x) :=
  (extend_lift H (subset_closure ((closed_full H).line h t))).first x

theorem flow_at (H : Stratified e D i c) (h : X ∈ alg (fullGroup H.horizontal))
    (m : X x = 0) (t : ℝ) : extend H (flow X t) (i x) = i x := by
  rw [flow_first H h,flow_short (y := 0) m (map_zero X),smul_zero,add_zero]

theorem flow_pair (H : Stratified e D i c) (h : X ∈ alg (fullGroup H.horizontal))
    (m : X x = y) (k : X y = 0) (t : ℝ) : extend H (flow X t) (i x) = i x + t • i y := by
  rw [flow_first H h,flow_short m k,map_add,map_smul]

theorem flow_ad (H : Stratified e D i c) (h : X ∈ alg (fullGroup H.horizontal))
    (t : ℝ) (u v : L) : extend H (flow X t) (e.ad u v) =
      e.ad (extend H (flow X t) u) (extend H (flow X t) v) :=
  (extend_lift H (subset_closure ((closed_full H).line h t))).bracket H u v

end QINilpotent.PaperII.Higher
