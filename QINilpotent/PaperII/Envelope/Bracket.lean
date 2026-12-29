module

public import QINilpotent.PaperII.Envelope.Contraction

/-! The bracket contraction is equivariant under congruence by
graded automorphisms. Differentiate to obtain the insertion rule. -/
@[expose] public section
namespace QINilpotent.PaperII.Envelope
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open FaceOrbit Wall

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

noncomputable def tensor (e : ExpChart G L) (i : V →ₗ[ℝ] L) :
    V →ₗ[ℝ] V →ₗ[ℝ] L :=
  LinearMap.mk₂ ℝ (fun x y => e.ad (i x) (i y))
    (fun x y z => by rw [map_add,map_add e.ad]; rfl)
    (fun c x y => by rw [map_smul,map_smul e.ad]; rfl)
    (fun x y z => by rw [map_add,map_add])
    (fun c x y => by rw [map_smul,map_smul])

noncomputable def test (e : ExpChart G L) (i : V →ₗ[ℝ] L) := contract (tensor e i)

theorem congruence (a : A ∈ operators (fullGroup H.horizontal)) (B : V →L[ℝ] V) :
    test e i (A*B*A†) = Retract.extend H A (test e i B) := by
  let b := stdOrthonormalBasis ℝ V
  have t := extend_lift H (subset_closure a)
  rw [test,transpose,formula,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change e.ad (i (A (B (b j)))) (i (A (b j))) =
    (Retract.extend H A).toLinearMap (e.ad (i (B (b j))) (i (b j)))
  rw [t.generator,t.first]

theorem insertion (m : X ∈ alg (fullGroup H.horizontal))
    (z : test e i B = 0) : test e i (X*B + B*X†) = 0 := by
  have q := ((flow_deriv_zero X).mul_const B).mul (flow_deriv_zero (X†))
  rw [flow_unit,flow_unit,mul_one,one_mul] at q
  change _ ∈ (test e i).ker
  apply deriv_mem q
  filter_upwards with t
  change test e i (flow X t * B * flow (X†) t) = 0
  rw [← adj_flow,congruence ((closed_full H).line m t),z,map_zero]

theorem word_rules (h : Vanishes (fullGroup H.horizontal) E P (test e i)) :
    Rules (fullGroup H.horizontal) E P (test e i) :=
  h.rules (closed_full H) fun _ m _ b => insertion m b

end QINilpotent.PaperII.Envelope
