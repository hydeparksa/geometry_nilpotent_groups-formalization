module

public import QINilpotent.PaperII.SymbolTestWeight.Gauge

/-! The absence of a homogeneous homology class gives a boundary lift in
exactly the same bidegree. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolTest
open Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {n j k r q : ℕ} {u v : V} {x y : L} {C : Chain L n} {B : Chain L (n+1)}
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L}

omit [FiniteDimensional ℝ V] in
theorem boundary_natural (m : Realises H a A) (B : Chain L (n+1)) :
    boundaryMap H n (pushChain A _ B) = pushChain A _ (boundaryMap H n B) := by
  apply ContinuousLinearMap.ext
  intro b
  rw [Homology.push_apply,boundary_apply,boundary_apply,ce_pull H (Homology.bracket m),
    Homology.push_apply]

omit [FiniteDimensional ℝ V] in
theorem push_weight (m : Realises H a A) (d : chainWeight e D j C) :
    chainWeight e D j (pushChain A _ C) := by
  intro r hr b
  have eq : (b.compContinuousLinearMap (D.linear e r)).compContinuousLinearMap A =
      (b.compContinuousLinearMap A).compContinuousLinearMap (D.linear e r) := by
    apply ContinuousAlternatingMap.ext
    intro v
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      Function.comp_def,graded m hr]
  rw [Homology.push_apply,eq,Homology.push_apply,d _ hr]

theorem lift_boundary (g : Generated (fullGroup H.horizontal) Y μ)
    (b : Pure H μ j δ B) (h : B ∈ boundaries H n j) :
    ∃ C : Chain L (n+2), Pure H μ j δ C ∧ boundaryMap H _ C = B := by
  obtain ⟨C,d,p⟩ := boundaries_iff.mp h
  obtain ⟨P⟩ := projection g.polar (kernel_stable H (n+1))
  obtain ⟨J,t,_⟩ := Gauge.correction P j
  have eq {z : Chain L (n+2)} (k : chainWeight e D j z) :
      J (boundaryMap H _ z) = z + (-1 : ℝ) • P.P z := by
    rw [t _ k]
    apply ContinuousLinearMap.ext
    intro u
    change z u - P.P z u = z u + (-1:ℝ) • P.P z u
    simp [sub_eq_add_neg]
  have z : J B = C + (-1:ℝ) • P.P C := p ▸ eq d
  refine ⟨J B,⟨?_,?_⟩,?_⟩
  · intro r hr u
    rw [z]
    change C _ + (-1:ℝ) • P.P C _ = r^j • (C _ + (-1:ℝ) • P.P C _)
    rw [d _ hr,P.degree d _ hr,smul_add,smul_comm (-1:ℝ)]
  · intro Z
    obtain ⟨a,m⟩ := toral_realises g Z
    have q := eq (push_weight m d)
    rw [boundary_natural m,p,b.2 Z,map_smul,P.comm m] at q
    rw [q,z,map_add,map_smul]
  · have w : boundaryMap H (n+1) (P.P C) = 0 := P.mem C
    rw [z,map_add,map_smul,w,smul_zero,add_zero,p]

/-- Every cycle of any higher degree and no greater loss is a boundary. -/
def NoHigher (H : Stratified e D i c) (Y : T) (μ : T →ₗ[ℝ] ℝ) (n q : ℕ) (κ : T →ₗ[ℝ] ℝ) :=
  ∀ ⦃j⦄, q < j → ∀ ⦃δ⦄, κ-δ ∈ cone H Y → ∀ ⦃B : Chain L (n+1)⦄,
    Pure H μ j δ B → Cycle e B → B ∈ boundaries H n j

end SymbolTest

end QINilpotent.PaperII
