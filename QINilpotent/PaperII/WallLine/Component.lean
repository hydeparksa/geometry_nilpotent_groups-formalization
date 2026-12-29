module

public import QINilpotent.PaperII.WallLine.Endpoints

/-! If a component of the compact stabiliser contains a
representative fixing one unit lowering, the bracket test on that
component forces the wall to commute. -/
@[expose] public section
namespace QINilpotent.PaperII.WallLine
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open FaceOrbit Wall Envelope

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}

theorem commutes_of_rot (a : A ∈ operators (K G)) (h : rot A X = X) : Commute X A := by
  change X*A = A*X
  have t := congrArg (· * A) h
  rw [rot_eq,mul_assoc,(mem_K.mp a).2,mul_one] at t
  exact t.symm

theorem Data.letter (d : Data G D μ α) (a : A ∈ operators (K G))
    (l : X ∈ rootSpace G T (-α)) (h : rot A X = X) :
    Letter G (piece μ {α}) (A*(piece μ {α}).starProjection) X := by
  refine ⟨l.1,(d.raise l).1,down l,d.up l,
    (commutes_of_rot a h).mul_right (projection (down l) (d.up l)),?_⟩
  have t : rot A (X†) = X† := by rw [← rot_adj,h]
  exact (commutes_of_rot a t).mul_right (projection (d.up l)
    (by rw [ContinuousLinearMap.adjoint_adjoint]; exact down l))

section Test
variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
variable {A B P Q : V →L[ℝ] V} {a : V ≃ₗ[ℝ] V}
open Stratified

theorem Data.test (d : Data (fullGroup H.horizontal) Y μ α)
    (a : A ∈ operators (Face.stabiliser (fullGroup H.horizontal) (piece μ {α})))
    (u : UnitLowering (fullGroup H.horizontal) α X) (h : rot A X = X)
    (v : Vanishes (fullGroup H.horizontal) (piece μ {α})
      (A*(piece μ {α}).starProjection) (Envelope.test e i)) :
    Path.Commutes e i (piece μ {α}) := by
  obtain ⟨x,m,z⟩ := d.unit_top
  have nz : x ≠ 0 := norm_ne_zero_iff.mp (by rw [z]; exact one_ne_zero)
  obtain ⟨n,k⟩ := d.mark d.node.1
  obtain ⟨b,t⟩ := d.last u k m nz
  obtain ⟨orth,p⟩ := member.mp a
  have r := (commutes_of_rot orth h).pow_left n
  have l : A ((X^n) x) ∈ hSpace T (mirror α μ) := by
    change (A*X^n) x ∈ _
    rw [← r.eq]
    change (X^n) (A x) ∈ _
    rw [d.formula u.1 k m z (p _ (start_le _ _ m))]
    exact Submodule.smul_mem _ _ b
  have nt : A ((X^n) x) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [orthogonal_norm (mem_K.mp orth).2]; exact norm_ne_zero_iff.mpr t)
  apply d.endpoints m nz l nt
  have f := (word_rules v).power (d.letter orth u.1 h) n
  rw [← mul_assoc,r.eq,mul_assoc,Envelope.test,
    Envelope.rank_one _ x (A ((X^n) x)) (by
      intro w
      change A ((X^n) ((piece μ {α}).starProjection w)) = _
      rw [d.rank_one u.1 k m z,map_smul])] at f
  rw [ExpChart.ad_skew H.smooth,show e.ad (i (A ((X^n) x))) (i x) = 0 from f,neg_zero]

end Test

end QINilpotent.PaperII.WallLine
