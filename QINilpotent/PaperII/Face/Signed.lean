module

public import QINilpotent.PaperII.Face.Euler

/-! The grading defines dilations for every real scalar.
In particular horizontal negation acts by the parity of the weight. -/
@[expose] public section
namespace QINilpotent.PaperII.Face
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Forms Homology Euler Stratified Retract Detection Coercivity
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {E F : Submodule ℝ V} {P Q X : V →L[ℝ] V} {B : L →L[ℝ] L}
    {T : Submodule ℝ (V →L[ℝ] V)} {Y Z : T} {S R : Set (T →ₗ[ℝ] ℝ)} {r s : ℝ}
    {M : Subgroup (V ≃ₗ[ℝ] V)} {α β μ ν : T →ₗ[ℝ] ℝ}

noncomputable def signed (H : Stratified e D i c) (r : ℝ) : L →L[ℝ] L :=
  (∑ k ∈ Finset.range c, r^(k+1) • H.layer k).toContinuousLinearMap

omit [FiniteDimensional ℝ V]

theorem signed_layer (H : Stratified e D i c) (r : ℝ) {y : L} (a : y ∈ stratum e i n) :
    signed H r y = r^(n+1) • y := by
  rcases lt_or_ge n c with m | m
  · change (∑ k ∈ Finset.range c, r^(k+1) • H.layer k) y = _
    rw [LinearMap.sum_apply,Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr m)]
    · rw [LinearMap.smul_apply,H.layer_eq a]
    · intro k _ h
      rw [LinearMap.smul_apply,H.layer_zero (Ne.symm h) a,smul_zero]
  · rw [H.higher_zero m,Submodule.mem_bot] at a
    rw [a,map_zero,smul_zero]

theorem signed_lift (H : Stratified e D i c) (r : ℝ) :
    Lift e i (r • (1 : V →L[ℝ] V)) (signed H r).toLinearMap where
  first v := by
    change signed H r (i v) = i (r • v)
    rw [signed_layer H r (mem_first_stratum _ _ _),pow_one,map_smul]
  generator v y := by
    change signed H r (e.ad (i v) y) = e.ad (i (r • v)) (signed H r y)
    induction y using H.layer_induction with
    | zero => simp
    | add x y a b => rw [map_add,map_add,a,b,map_add,map_add]
    | mem k x h =>
      rw [signed_layer H r (mem_next_stratum v h),signed_layer H r h,map_smul i,
        map_smul e.ad,smul_apply,map_smul,smul_smul,pow_succ']

theorem signed_tuple (H : Stratified e D i c) (r : ℝ) {v : Fin n → L}
    (h : Tuple e i c j v) (α : Form L n) :
    α.compContinuousLinearMap (signed H r) v = r^j * α v := by
  obtain ⟨d,h,rfl⟩ := h
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have eq : signed H r ∘ v = fun a => r^(d a+1) • v a :=
    funext fun a => signed_layer H r (h a).2
  rw [eq]
  have b := α.toAlternatingMap.map_smul_univ (fun a => r^(d a+1)) v
  rwa [Finset.prod_pow_eq_pow_sum,smul_eq_mul] at b

theorem signed_action (H : Stratified e D i c) (r : ℝ) {x : Chain L n}
    (w : chainWeight e D j x) : pushChain (signed H r) n x = r^j • x := by
  apply ContinuousLinearMap.ext
  intro α
  have eq : project H n j (α.compContinuousLinearMap (signed H r)) = r^j • project H n j α := by
    apply tuple_ext H
    intro k v h
    rw [h.value H,signed_tuple H r h,smul_apply,h.value H,smul_eq_mul]
    split
    · subst k; rfl
    · rw [mul_zero]
  rw [Homology.push_apply,← project_eval H w,eq,map_smul,project_eval H w]
  rfl

end QINilpotent.PaperII.Face
