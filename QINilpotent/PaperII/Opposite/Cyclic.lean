module

public import QINilpotent.PaperII.Opposite.Degree

/-! Cyclicity and the skew-adjointness of each lowering for a singular pairing. -/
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
    {A : V →L[ℝ] V} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {J I : Set (T →ₗ[ℝ] ℝ)}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {C : Chain L n} {N : Submodule ℝ L}
    {ι : Type*} [DecidableEq ι] [Fintype ι] {d : Listing (fullGroup H.horizontal) Y μ ι}
    {a₀ : Option ι → ℤ} {m : Model H W}
    {r₁ r₂ : List ι} {a b : Option ι → ℤ} {o l : ι} {z w : W} {P : Submodule ℝ W}
namespace Spectrum
variable (s₀ : Spectrum d m)
include s₀

theorem cyclic (f : Frame (fullGroup H.horizontal) Y μ x) (t : s₀.embed x ∈ P)
    (k : ∀ o, s₀.down o ∈ preserving P) : s₀.level 0 ≤ P := by
  have v : d.face ≤ P.comap s₀.embed := by
    refine f.minimal_by_lines d.subset t ?_
    rintro _ ⟨o,rfl⟩
    refine ⟨_,d.lowering o,?_⟩
    intro w h
    change s₀.embed (d.lower o w) ∈ P
    rw [← s₀.on_first (d.lowering o).1.1]
    exact k o _ h
  intro u h
  obtain ⟨y,g,rfl⟩ := s₀.initial.mp h
  exact v g

theorem commute_down (k : d.matrix.entry (some o) (some l) = 0) (z : W) :
    s₀.down o (s₀.down l z) = s₀.down l (s₀.down o z) := by
  have v : d.root l (sharp T (d.root o)) = 0 := by
    rw [evaluate (d.ne o),← d.old_entry,k,Int.cast_zero,zero_mul]
  have t := orthogonal_nodes d.toChamber (d.node o) (d.node l) v (d.lowering o).1 (d.lowering l).1
  have g := m.ρ.d_br d.closed (d.lowering o).1.1 (d.lowering l).1.1
  rw [t,map_zero] at g
  exact sub_eq_zero.mp (DFunLike.congr_fun g.symm z)

def singular (z : W) := ∀ o, ((s₀.down o)†) z = 0

theorem transfer (h : s₀.singular z) (o : ι) (w y : W) :
    ⟪s₀.product w (s₀.down o y),z⟫ = -⟪s₀.product (s₀.down o w) y,z⟫ := by
  have u := congrArg (fun u => ⟪u,z⟫) (s₀.product_rule (d.lowering o).1.1 w y)
  change ⟪s₀.down o (s₀.product w y),z⟫ =
    ⟪s₀.product (s₀.down o w) y + s₀.product w (s₀.down o y),z⟫ at u
  rw [← ContinuousLinearMap.adjoint_inner_right,h _,inner_zero_right,inner_add_left] at u
  linarith

end Spectrum

end QINilpotent.PaperII.Higher
