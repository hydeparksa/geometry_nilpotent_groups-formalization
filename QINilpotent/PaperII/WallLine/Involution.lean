module

public import QINilpotent.PaperII.WallLine.Reversal

/-! Every element of the reversing component is an involution
on the wall. In the absence of a horizontal fixed vector it acts as
minus the identity, fixing every bracket of two wall vectors. -/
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

theorem Thin.involution (d : Thin G D μ α X)
    (a : A ∈ operators (Face.stabiliser G (piece μ {α})))
    (b : B ∈ MatrixGroup.principal (Face.stabiliser G (piece μ {α})))
    (p : B*A ∈ preserving (hSpace T μ)) (h : rot (B*A) X = -X)
    (m : x ∈ piece μ {α}) : A (A x) = x := by
  let E := piece μ {α}
  have j := principal_sub _ b
  have k := operators_mul j a
  have t := reverse_polynomial (d.reverse_axis k h) (d.polynomial b)
  have f : compress E E A = (compress E E B)† * compress E E (B*A) := by
    rw [compress_adj,← compress_mul _ (member.mp k).2,← mul_assoc,
      (mem_K.mp (member.mp j).1).2,one_mul]
  have s : (compress E E A)† = compress E E A := by
    rw [f,adj_mul,ContinuousLinearMap.adjoint_adjoint,d.symmetric k p h]
    exact t.symm
  have o := DFunLike.congr_fun s (⟨x,m⟩ : E)
  rw [compress_adj] at o
  have e := congrArg Subtype.val o
  rw [compress_value (member.mp (adj_mem_stab a)).2,compress_value (member.mp a).2] at e
  have r : (A†) x = A x := e
  rw [← r]
  change (A*A†) x = x
  rw [K_mul_adj (member.mp a).1]
  rfl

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

theorem free_involution
    (a : A ∈ operators (Face.stabiliser (fullGroup H.horizontal) E))
    (h : Envelope.Free H E A) (sq : ∀ x ∈ E, A (A x) = x) : Path.Commutes e i E := by
  obtain ⟨o,p⟩ := member.mp a
  have u := (mem_K.mp o).1
  have minus (x : V) (m : x ∈ E) : A x = -x := by
    apply eq_neg_iff_add_eq_zero.mpr
    exact h.horizontal u (E.add_mem (p _ m) m) (by rw [map_add,sq x m,add_comm])
  intro x m y n
  apply h _ (closed_algebraSpan H.smooth (Envelope.first e i m) (Envelope.first e i n))
  have t := extend_lift H (subset_closure u)
  change (Retract.extend H A).toLinearMap (e.ad (i x) (i y)) = _
  rw [t.generator,t.first,minus x m,minus y n]
  simp

end Test

end QINilpotent.PaperII.WallLine
