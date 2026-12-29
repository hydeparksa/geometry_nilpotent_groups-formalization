module

public import QINilpotent.PaperII.Envelope.Projection

/-! Absence of nonzero fixed vectors is open. The resulting linear
bracket identity extends from a neighbourhood to the component. -/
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

def Free (H : Stratified e D i c) (E : Submodule ℝ V) (A : V →L[ℝ] V) :=
  ∀ v ∈ leafSpace e i E, Retract.extend H A v = v → v = 0

theorem Free.horizontal (m : A ∈ operators (fullGroup H.horizontal))
    (h : Free H E A) (v : x ∈ E) (p : A x = x) : x = 0 := by
  apply H.injective
  rw [map_zero]
  exact h _ (first e i v) (((extend_lift H (subset_closure m)).first _).trans (congrArg i p))

noncomputable def difference (H : Stratified e D i c) (E : Submodule ℝ V) (A : V →L[ℝ] V) :=
  (Retract.extend H A - 1).comp (leafSpace e i E).subtypeL

theorem free_iff : Free H E A ↔ Function.Injective (difference H E A) := by
  change _ ↔ Function.Injective (difference H E A).toLinearMap
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  constructor
  · intro h v a
    exact Subtype.ext (h _ v.property (sub_eq_zero.mp a))
  intro t v m a
  exact congrArg Subtype.val (t ⟨v,m⟩ (sub_eq_zero.mpr a))

theorem Free.near (h : Free H E A) : ∀ᶠ B in 𝓝 1, Free H E (B*A) := by
  have t : Continuous (fun B => difference H E (B*A)) :=
    (((extend_cont H).comp (continuous_id.mul_const A)).sub continuous_const).clm_comp continuous_const
  have a : Function.Injective (difference H E (1*A)) := by rwa [one_mul,← free_iff]
  exact ((ContinuousLinearMap.isOpen_injective.preimage t).eventually_mem a).mono
    fun _ m => free_iff.mpr m

theorem Free.vanish (m : A ∈ operators (Face.stabiliser (fullGroup H.horizontal) E))
    (h : Free H E A) : Vanishes (fullGroup H.horizontal) E (A*E.starProjection) (test e i) := by
  let M := (test e i).ker.comap (LinearMap.mulRight ℝ (A*E.starProjection))
  intro C c
  refine (closed (closed_full H) E).linear (T := M) ?_ c
  filter_upwards [h.near] with B v b
  change test e i (B * (A * E.starProjection)) = 0
  rw [← mul_assoc]
  have z := operators_mul b m
  exact v _ (lands H (member.mp z).2) (fixes z)

end QINilpotent.PaperII.Envelope
