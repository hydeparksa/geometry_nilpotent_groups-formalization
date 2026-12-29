module

public import QINilpotent.PaperII.RankChains.Euler

/-! Contraction by a covector is dual to wedging with it. Its anticommutator with insertion is scalar. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}
    {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {ρ : Rep (fullGroup H.horizontal) W}
    {z : W}
    {C : Chain L n}
    {m l : ℕ} {ξ : L →L[ℝ] ℝ}

omit [FiniteDimensional ℝ L] in
theorem wedge_sum (ξ : L →L[ℝ] ℝ) (a b : Form L n) : wedge ξ (a+b) = wedge ξ a + wedge ξ b := by
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [add_apply,Forms.wedge_apply,mul_add,smul_add,Finset.sum_add_distrib]

noncomputable def delete (n : ℕ) (ξ : L →L[ℝ] ℝ) : Chain L (n+1) →ₗ[ℝ] Chain L n where
  toFun C := LinearMap.toContinuousLinearMap {
    toFun := fun a : Form L n => C (wedge ξ a)
    map_add' := fun a b => by rw [wedge_sum,map_add]
    map_smul' := fun r a => by rw [wedge_smul_right,map_smul]; rfl }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem delete_apply (ξ : L →L[ℝ] ℝ) (C : Chain L (n+1)) (a : Form L n) :
    delete n ξ C a = C (wedge ξ a) := rfl

omit [FiniteDimensional ℝ L] in
theorem curry_wedge (ξ : L →L[ℝ] ℝ) (u : L) (a : Form L (n+1)) :
    (wedge ξ a).curryLeft u = ξ u • a - wedge ξ (a.curryLeft u) := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [ContinuousAlternatingMap.curryLeft_apply_apply,Forms.wedge_apply,Fin.sum_univ_succ,
    sub_apply,smul_apply,smul_eq_mul,Forms.wedge_apply,sub_eq_add_neg,← Finset.sum_neg_distrib]
  simp only [Matrix.cons_val_zero,Fin.val_zero,pow_zero,one_smul,Fin.removeNth_zero,
    Fin.val_succ,pow_succ,mul_neg_one,neg_smul,Matrix.cons_val_succ,Neutral.remove_cons,
    ContinuousAlternatingMap.curryLeft_apply_apply]
  rfl

theorem homotopy (ξ : L →L[ℝ] ℝ) (u : L) (C : Chain L (n+1)) :
    delete (n+1) ξ (insertAt (n+1) u C) + insertAt n u (delete n ξ C) = ξ u • C := by
  apply ContinuousLinearMap.ext
  intro a
  rw [add_apply,delete_apply,insert_apply,insert_apply,delete_apply,curry_wedge,map_sub,
    map_smul,sub_add_cancel]
  rfl

theorem constant (ξ : L →L[ℝ] ℝ) (u : L) (C : Chain L 0) :
    delete 0 ξ (insertAt 0 u C) = ξ u • C := by
  apply ContinuousLinearMap.ext
  intro a
  have t : (wedge ξ a).curryLeft u = ξ u • a := by
    apply ContinuousAlternatingMap.ext
    intro v
    rw [ContinuousAlternatingMap.curryLeft_apply_apply,Forms.wedge_apply,Fin.sum_univ_one]
    simp
  rw [delete_apply,insert_apply,t,map_smul]
  rfl

theorem natural_delete (ξ : L →L[ℝ] ℝ) (C : Chain L (n+1))
    (h : ξ.comp A = t • ξ) :
    delete n ξ (pushChain A _ C) = t • pushChain A _ (delete n ξ C) := by
  apply ContinuousLinearMap.ext
  intro a
  rw [delete_apply,Homology.push_apply,wedge_pull,h,wedge_smul,map_smul]
  rfl

end QINilpotent.PaperII.RankOne
