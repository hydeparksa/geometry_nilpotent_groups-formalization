module

public import QINilpotent.PaperII.Retract.Restriction

/-! The hypothesis of the top test concerns an arbitrary fixed
homology class of positive degree. Produce a homogeneous one in the
ambient algebra, still represented by a chain on the leaf. -/
@[expose] public section
namespace QINilpotent.PaperII.Retract
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Forms Homology Euler Stratified
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {E F : Submodule ℝ V} {P Q X : V →L[ℝ] V} {B : L →L[ℝ] L}
    {R : leafSpace e i E →L[ℝ] leafSpace e i E} {M : Subgroup (V ≃ₗ[ℝ] V)}

def LeafClass (H : Stratified e D i c) (M : Subgroup (V ≃ₗ[ℝ] V)) (E : Submodule ℝ V) : Prop :=
  ∃ (n : ℕ) (x : Chain (leafSpace e i E) (n+1)), Cycle (H.leafChart E) x ∧
    x ∉ LinearMap.range (boundaryMap (H.leaf E) (n+1)) ∧
    ∀ a ∈ K M, operator a ∈ preserving E → ∀ A, Realises H a A →
      ∀ R : leafSpace e i E →L[ℝ] leafSpace e i E, Restricts A R →
        pushChain R (n+1) x - x ∈ LinearMap.range (boundaryMap (H.leaf E) (n+1))

structure Witness (H : Stratified e D i c) (M : Subgroup (V ≃ₗ[ℝ] V)) (E : Submodule ℝ V)
    (x : cycles e D n j) : Prop where
  live : x.val ∉ boundaries H n j
  supported : x.val ∈ LinearMap.range (includeChain e i E (n+1))
  invariant : ∀ a ∈ K M, operator a ∈ preserving E → ∀ A, Realises H a A →
    pushChain A _ x.val - x.val ∈ boundaries H n j

theorem LeafClass.witness (h : LeafClass H M E) (s : Split H E) :
    ∃ (n j : ℕ) (x : cycles e D n j), Witness H M E x := by
  obtain ⟨n,y,z,b,k⟩ := h
  obtain ⟨j,hj⟩ := homogeneous_part (H.leaf E) b
  let w := Euler.piece (H.leaf E) j y
  let x : cycles e D n j := ⟨_,include_cycle (H:=H) (E:=E) (piece_cycle (H.leaf E) j z)⟩
  refine ⟨n,j,x,fun h => hj (s.injective h),⟨w,rfl⟩,?_⟩
  intro a ha f A m
  obtain ⟨R,r⟩ := restriction m f
  have v := piece_invariant (H.leaf E) j (r.graded_map (lifts m) H) (k a ha f A m R r)
  change pushChain A _ (includeChain e i E _ w) - includeChain e i E _ w ∈ boundaries H n j
  rw [r.push]
  exact (included H E).boundaries_map v

theorem Witness.positive {x : cycles e D n j} (h : Witness H M E x) : 0 < j := by
  have ne : x.val ≠ 0 := by
    intro e
    exact h.live (e.symm ▸ (boundaries H n j).zero_mem)
  exact lt_of_lt_of_le (Nat.succ_pos _) (weight_lower H x.property.2 ne)

end QINilpotent.PaperII.Retract
