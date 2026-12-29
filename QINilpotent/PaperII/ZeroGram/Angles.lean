module

public import QINilpotent.PaperII.ZeroGram.Simple

/-! The Gram matrix of the lowered vectors has the root diagonal and no larger absolute off-diagonal entries. -/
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
    {R₁ : Finset (ι → ℤ)} {N₁ : Finset ι}
namespace Spectrum
variable (s₀ : Spectrum d m)
include s₀
variable (p : Profile d.matrix s₀.present a R₁) (g : Neighbours R₁ N₁)

include p g

theorem diagonal_inner (h : z ∈ s₀.fibre (a - Serre.unit (some o)))
    (e : ‖z‖^2 = factor (d.root o)) :
    ⟪s₀.down o z,s₀.down o z⟫ = d.root o (sharp T (d.root o)) := by
  rw [real_inner_self_eq_norm_sq,s₀.sizes (s₀.pos_near p o) h,
    label_at p.centre,s₀.above_zero p g h,Int.cast_neg,d.old_entry,
    evaluate (d.ne o),e,norm_zero]
  ring

theorem cross_norm (v : o ≠ l) (h : z ∈ s₀.fibre (a - Serre.unit (some o)))
    (e : ‖z‖^2 = factor (d.root o)) :
    ‖((s₀.down l)†) z‖^2 = -d.root o (coroot (d.root l)) * factor (d.root o) := by
  have t := s₀.sizes (s₀.pos_near p o) h l
  rw [s₀.side_zero p g v h,norm_zero,label_at p.centre,Int.cast_neg,d.old_entry,e] at t
  linarith

theorem off_inner (v : o ≠ l) (h : z ∈ s₀.fibre (a - Serre.unit (some o)))
    (e : ‖z‖^2 = factor (d.root o)) (k : w ∈ s₀.fibre (a - Serre.unit (some l)))
    (f : ‖w‖^2 = factor (d.root l)) :
    |⟪s₀.down o z,s₀.down l w⟫| ≤ -d.root o (sharp T (d.root l)) := by
  rw [← ContinuousLinearMap.adjoint_inner_right,s₀.mixed v,
    ← ContinuousLinearMap.adjoint_inner_left]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have t := nonpos d.toChamber (d.node o) (d.node l) (d.inj.ne v)
  apply le_of_sq_le_sq _ (neg_nonneg.mpr t)
  rw [mul_pow,s₀.cross_norm p g v h e,s₀.cross_norm p g v.symm k f,neg_sq,pow_two]
  nth_rw 2 [sharp_symm (d.root o) (d.root l)]
  rw [evaluate (d.ne l),evaluate (d.ne o)]
  exact le_of_eq (by ring)

end Spectrum

end QINilpotent.PaperII.Higher
