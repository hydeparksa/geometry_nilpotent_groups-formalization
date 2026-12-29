module

public import QINilpotent.PaperII.Higher.Obstruction

/-! A face class is specified by a cycle. The transformation laws hold modulo the boundaries on the face. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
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
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {b : ℕ} {C : Chain L n} {N : Submodule ℝ L}

noncomputable abbrev faceAlgebra (e : ExpChart G L) (i : V →ₗ[ℝ] L)
    (μ : T →ₗ[ℝ] ℝ) (J : Set (T →ₗ[ℝ] ℝ)) :=
  leafSpace e i (piece μ J)

structure FaceClass (H : Stratified e D i c) (Y : T) (μ : T →ₗ[ℝ] ℝ)
    (J : Set (T →ₗ[ℝ] ℝ)) (j : ℕ) (ξ : T →ₗ[ℝ] ℝ) (C : Chain L n) : Prop where
  cycle : C ∈ cyclesOn H (faceAlgebra e i μ J) n
  live : C ∉ boundsOn H (faceAlgebra e i μ J) n
  homogeneous : WallSpectrum.Homogeneous H (faceAlgebra e i μ J) j C
  eigen : ∀ Z : T, pushChain (extend H (flow Z.val 1)) n C +
    (-Real.exp (((j:ℝ) • μ - ξ) Z)) • C ∈ boundsOn H (faceAlgebra e i μ J) n
  highest : ∀ β ∈ positive (fullGroup H.horizontal) Y, β ∈ AddSubmonoid.closure J →
    ∀ X ∈ rootSpace (fullGroup H.horizontal) T β, ∀ t : ℝ,
      pushChain (extend H (flow X t)) n C + (-1:ℝ) • C ∈ boundsOn H (faceAlgebra e i μ J) n

theorem degree_eq (g : PolarGroup (fullGroup H.horizontal)) (h : Words e i c σ q)
    {C : cyclesOn H N (n+1)} (hc : WallSpectrum.Homogeneous H N j C.val)
    (nz : WallSpectrum.component h k C ≠ 0) : k = j := by
  have hp : (0:ℝ) < 2 := by norm_num
  have a := WallSpectrum.component_act g h k C (scalar_blocks H 2 hp) (r := 2^j)
    (by rw [extend_dilation H hp]; exact hc _ hp)
  rw [Face.scalar_class g h hp] at a
  exact (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective
    (smul_left_injective ℝ nz a)

namespace Frame
variable (f : Frame (fullGroup H.horizontal) Y μ x)
include f

theorem survives (a : J ⊆ nodes (fullGroup H.horizontal) Y)
    (hc : C ∈ part (faceAlgebra e i μ J) n) (hb : C ∉ boundsOn H (faceAlgebra e i μ J) n) :
    C ∉ LinearMap.range (boundaryMap H n) := by
  obtain ⟨Z,hz⟩ := outside f.toChamber a
  let E := piece μ J
  let P := extend H E.starProjection
  have l : Lift e i E.starProjection P.toLinearMap :=
    extend_lift H (projection_limit (f.exposes hz) f.torus.toCommuting)
  have w : ∀ u ∈ faceAlgebra e i μ J, P u = u := fun _ h =>
    Retract.fixes l (E := E) (fun _ hx => Submodule.starProjection_eq_self_iff.mpr hx) h
  have m : Neutral.Preserves e ⊤ P := ⟨l.bracket H,fun _ _ => trivial⟩
  rintro ⟨B,hB⟩
  apply hb
  refine ⟨pushChain P _ B,push_part (M := ⊤)
    (fun v _ => lands H l (Submodule.starProjection_apply_mem E) v) (by rw [part_top]; trivial),?_⟩
  rw [m.boundary H,hB,WallSpectrum.push_fixed w hc]

end Frame

end QINilpotent.PaperII.Higher
