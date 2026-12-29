module

public import QINilpotent.PaperII.Homology.Exact

/-! The class map on homogeneous cycles is surjective, has the
ordinary boundaries as kernel and intertwines the two actions. -/
@[expose] public section
namespace QINilpotent.PaperII.Homology
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Forms Cartan
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L}

section
omit [FiniteDimensional ℝ V]

theorem class_map_exists (H : Stratified e D i c) (hq : Function.Surjective q) (n j : ℕ) :
    ∃ f : cycles e D n j →ₗ[ℝ] classes H q n j,
      ∀ C, evaluate H q n j (f C) = pairing H n j C.val := by
  obtain ⟨g,hg⟩ := (evaluate H q n j).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (evaluate_injective H q n j))
  refine ⟨g.comp ((pairing H n j).comp (cycles e D n j).subtype),?_⟩
  intro C
  have hm : pairing H n j C.val ∈ LinearMap.range (evaluate H q n j) := by
    rw [evaluate_range H hq]
    exact ⟨_,C.property,rfl⟩
  obtain ⟨v,hv⟩ := hm
  change evaluate H q n j (g (pairing H n j C.val)) = _
  rw [← hv,← LinearMap.comp_apply g,hg,LinearMap.id_apply]

noncomputable def classOf (H : Stratified e D i c) (hq : Function.Surjective q) (n j : ℕ) :=
  Classical.choose (class_map_exists H hq n j)

theorem class_eval (H : Stratified e D i c) (hq : Function.Surjective q)
    (C : cycles e D n j) : evaluate H q n j (classOf H hq n j C) = pairing H n j C.val :=
  (class_map_exists H hq n j).choose_spec C

theorem class_surjective (H : Stratified e D i c) (hq : Function.Surjective q) (n j : ℕ) :
    Function.Surjective (classOf H hq n j) := by
  intro v
  refine ⟨⟨chain q (n+1) v.val,v.property.1⟩,evaluate_injective H q n j ?_⟩
  rw [class_eval]
  rfl

theorem class_zero (H : Stratified e D i c) (hq : Function.Surjective q)
    (C : cycles e D n j) : classOf H hq n j C = 0 ↔ C.val ∈ boundaries H n j := by
  rw [← (evaluate_injective H q n j).eq_iff,class_eval,map_zero]
  exact ⟨fun h => ⟨C.property,h⟩,fun h => h.2⟩

theorem class_kernel (H : Stratified e D i c) (hq : Function.Surjective q)
    (C : cycles e D n j) : classOf H hq n j C = 0 ↔
      ∃ B : Chain L (n+2), chainWeight e D j B ∧ boundaryMap H (n+1) B = C.val :=
  (class_zero H hq C).trans boundaries_iff

end

theorem class_equivariant (p : PolarGroup (fullGroup H.horizontal)) (h : Words e i c σ q)
    (m : Realises H a A) (C : cycles e D n j) :
    classOf H (h.surjective H) n j ⟨pushChain A _ C.val,push_cycle m C.property⟩ =
      (representation p h n j).act (operator a) (classOf H (h.surjective H) n j C) := by
  apply evaluate_injective H q n j
  rw [class_eval]
  apply LinearMap.ext
  intro α
  change C.val (α.val.compContinuousLinearMap A) =
    chain q (n+1) ((representation p h n j).act (operator a) _).val α.val
  rw [class_action p h m,push_apply]
  exact (LinearMap.congr_fun (class_eval H (h.surjective H) C)
    ⟨_,closed_pull m α.property.1,weight_pull m α.property.2⟩).symm

end QINilpotent.PaperII.Homology
