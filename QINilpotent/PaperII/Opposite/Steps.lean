module

public import QINilpotent.PaperII.Opposite.Paths

/-! Two or three consecutive lowerings survive by the norm identity, even away from a string endpoint. -/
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

omit s₀ in
theorem return_ne {P : W →L[ℝ] W} (v : P z ≠ 0) : (P†) (P z) ≠ 0 := by
  intro b
  have t := ContinuousLinearMap.adjoint_inner_left P z (P z)
  rw [b,inner_zero_left,real_inner_self_eq_norm_sq] at t
  exact (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr v)).ne t

theorem next_bound (p : 0 < a none) (h : z ∈ s₀.fibre a) (v : s₀.down o z ≠ 0) :
    -((Serre.mark d.matrix (some o) a : ℝ)+2) * ‖s₀.down o z‖^2 <
      ‖s₀.down o (s₀.down o z)‖^2 := by
  have g := s₀.sizes (by simpa [Serre.unit] using p) (s₀.shift_down p h o) o
  rw [Serre.mark_add,Serre.mark_unit,Serre.Datum.entry,ite_eq_left rfl,Int.cast_add,Int.cast_ofNat] at g
  linarith [sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (return_ne v))]

theorem two_steps (p : 0 < a none) (h : z ∈ s₀.fibre a) (v : z ≠ 0)
    (t : Serre.mark d.matrix (some o) a = -2) : s₀.down o (s₀.down o z) ≠ 0 := by
  have r := s₀.next_bound p h (s₀.descend p h v (o := o) (by omega))
  intro e
  rw [e,t,norm_zero] at r
  norm_num at r

theorem three_steps (p : 0 < a none) (h : z ∈ s₀.fibre a) (v : z ≠ 0)
    (t : Serre.mark d.matrix (some o) a = -3) :
    s₀.down o (s₀.down o (s₀.down o z)) ≠ 0 := by
  have r := s₀.next_bound p h (s₀.descend p h v (o := o) (by omega))
  have g := s₀.sizes (by simpa [Serre.unit] using p)
    (s₀.shift_down (by simpa [Serre.unit] using p) (s₀.shift_down p h o) o) o
  intro e
  rw [e,norm_zero,Serre.mark_add,Serre.mark_add,t,Serre.mark_unit,Serre.Datum.entry,ite_eq_left rfl] at g
  rw [t] at r
  have b := sq_nonneg ‖((s₀.down o)†) (s₀.down o (s₀.down o z)) - s₀.down o z‖
  rw [norm_sub_sq_real,ContinuousLinearMap.adjoint_inner_left,real_inner_self_eq_norm_sq] at b
  norm_num at g r
  linarith

end Spectrum

end QINilpotent.PaperII.Higher
