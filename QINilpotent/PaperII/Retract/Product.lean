module

public import QINilpotent.PaperII.Retract.Leaves

/-! Compatibility of lifts with composition and the given dilations. -/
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

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ L] in
theorem product_lift (u : Lift e i P A.toLinearMap) (v : Lift e i Q B.toLinearMap) :
    Lift e i (P*Q) (A*B).toLinearMap where
  first x := by
    change A.toLinearMap (B.toLinearMap (i x)) = _
    rw [v.first,u.first]
    rfl
  generator x y := by
    change A.toLinearMap (B.toLinearMap (e.ad (i x) y)) = _
    rw [v.generator,u.generator]
    rfl

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ L] in
theorem scale (H : Stratified e D i c) (u : Lift e i P A.toLinearMap)
    {r : ℝ} (hr : 0 < r) (z : L) : D.linear e r (A z) = A (D.linear e r z) := by
  induction z using H.layer_induction with
  | zero => simp
  | add y z h k => rw [map_add,map_add,h,k,map_add,map_add]
  | mem j z hz => rw [H.weight (show A z ∈ stratum e i j from u.graded j z hz) hr,H.weight hz hr,map_smul]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ L] in
theorem dilation (H : Stratified e D i c) {r : ℝ} (hr : 0 < r) :
    Lift e i (r • (1 : V →L[ℝ] V)) (D.linear e r).toLinearMap where
  first v := by
    change D.linear e r (i v) = i (r • v)
    rw [H.linear_first hr,map_smul]
  generator v y := by
    change D.linear e r (e.ad (i v) y) = e.ad (i (r • v)) (D.linear e r y)
    rw [H.linear_ad hr,H.linear_first hr,map_smul i]

theorem extend_one (H : Stratified e D i c) : extend H 1 = 1 :=
  extend_eq (Homology.identity H)

theorem extend_mul (H : Stratified e D i c) (m : P ∈ operators (fullGroup H.horizontal))
    (n : Q ∈ operators (fullGroup H.horizontal)) : extend H (P*Q) = extend H P * extend H Q := by
  obtain ⟨a,ma,rfl⟩ := m
  obtain ⟨b,mb,rfl⟩ := n
  have u := product_lift (lifts (extend_realises H ma)) (lifts (extend_realises H mb))
  exact extend_eq (a:=a*b) (u.realise (b:=a*b) H)

end QINilpotent.PaperII.Retract
