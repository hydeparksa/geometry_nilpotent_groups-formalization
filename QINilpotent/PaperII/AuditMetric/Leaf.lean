module

public import QINilpotent.PaperII.AuditMetric.Comparison
public import QINilpotent.PaperII.Statements.Translation
public import QINilpotent.PaperII.Shared.LeafQuotient

/-! For the leaf, both the metric and the quotient in the rigidity hypothesis can be taken internally. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit
open Module MeasureTheory Measure Filter Topology Set Metric NNReal Weak
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    (H : Stratified e D i c) [IsIsometricSMul G G]

variable (E : Submodule ℝ V)

def intrinsicLeaf : Prop :=
  let d := H.leafChart E
  let j := Stratified.leafIncl e i E
  let P := (H.leaf E).horizontal
  let N := (H.leaf E).tensor.first
  ∀ F : H.horizontal.H E ≃ H.horizontal.H E, intrinsicLip d j F → intrinsicLip d j F.symm →
    ∃ A : E →ₗ[ℝ] E ⧸ N, ∀ h, N.mkQ (P.p (F h)) = N.mkQ (P.p (F 1)) + A (P.p h)

omit [IsIsometricSMul G G] [FiniteDimensional ℝ V] in
theorem kernel_iff (v : E) :
    v ∈ (H.leaf E).tensor.first ↔ v.val ∈ H.tensor.restricted E := by
  rw [Triple.mem_first]
  constructor
  · intro h
    refine ⟨v.property,fun a ha b hb => ?_⟩
    rw [← H.leaf_tensor E v ⟨a,ha⟩ ⟨b,hb⟩,h]
    rfl
  intro h y z
  exact Subtype.ext ((H.leaf_tensor E v y z).trans (h.2 _ y.property _ z.property))

theorem leaf_affine (h : intrinsicLeaf H E) :
    affineLeaf H.horizontal E (H.tensor.restricted E) := by
  intro F K J f g
  let Q := H.leaf E
  let U := H.tensor.restricted E
  let N := Q.tensor.first
  let d := N.mapQ U E.subtype (fun x hx => (kernel_iff H E x).mp hx)
  obtain ⟨A,u⟩ := h F ((lip_iff Q F).mpr ⟨K,f⟩) ((lip_iff Q F.symm).mpr ⟨J,g⟩)
  have read (x) : d (N.mkQ (Q.horizontal.p x)) = U.mkQL (H.horizontal.p x.val) := by
    rw [show Q = H.leaf E from rfl,H.leaf_projection]
    rfl
  refine ⟨d.comp A,fun x => ?_⟩
  have eq := congrArg d (u x)
  rw [map_add,read,read,H.leaf_projection] at eq
  exact eq

end QINilpotent.PaperII.Audit
