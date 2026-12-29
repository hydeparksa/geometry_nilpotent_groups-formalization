module

public import QINilpotent.PaperII.Higher.Sign

/-! Compare the infinitesimal action on face cycles with the action in ambient homology. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A : V →L[ℝ] V} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {J I : Set (T →ₗ[ℝ] ℝ)}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {b : ℕ} {C : Chain L n} {N : Submodule ℝ L}

open WallSpectrum

theorem component_evaluation (g : PolarGroup (fullGroup H.horizontal))
    (h : Words e i c σ q) (j : ℕ) (C : cyclesOn H N (n+1))
    (m : X ∈ operators (fullGroup H.horizontal)) (a : cocycles H (n+1) j) :
    evaluate H q n j ((representation g h n j).act X (component h j C)) a =
      pushChain (extend H X) (n+1) C.val a.val := by
  obtain ⟨l,w,rfl⟩ := m
  let b := extend_realises H w
  rw [WallSpectrum.component,← class_equivariant g h b,class_eval]
  change C.val (project H _ j (a.val.compContinuousLinearMap (extend H (operator l)))) = _
  rw [project_pure H (weight_pull b a.property.2),ite_eq_left rfl]
  rfl

theorem component_differential (g : PolarGroup (fullGroup H.horizontal))
    (h : Words e i c σ q) (j : ℕ) (C : cyclesOn H N (n+1))
    (m : X ∈ alg (fullGroup H.horizontal)) {v : Chain L (n+1)}
    (d : HasDerivAt (fun t => pushChain (extend H (flow X t)) (n+1) C.val) v 0)
    (b : v + (-r) • C.val ∈ boundsOn H N (n+1)) :
    (representation g h n j).d X (component h j C) = r • component h j C := by
  apply evaluate_injective H q n j
  apply LinearMap.ext
  intro a
  let P := ((evaluate H q n j).flip a).toContinuousLinearMap
  have t := P.hasFDerivAt.comp_hasDerivAt 0
    (Detection.vector_deriv (representation g h n j) X (component h j C))
  have u := d.clm_apply (hasDerivAt_const (0:ℝ) a.val)
  rw [map_zero,add_zero] at u
  have eq : evaluate H q n j ((representation g h n j).d X (component h j C)) a =
      v a.val := t.unique (u.congr_of_eventuallyEq
        (.of_forall fun s => component_evaluation g h j C ((closed_full H).line m s) a))
  rw [eq,map_smul,LinearMap.smul_apply,WallSpectrum.component,class_eval]
  change _ = r • C.val (project H _ j a.val)
  rw [project_pure H a.property.2,ite_eq_left rfl]
  obtain ⟨B,_,l⟩ := b
  have f := DFunLike.congr_fun l a.val
  rw [boundary_apply,show ce e a.val = 0 from a.property.1,map_zero,add_apply,
    smul_apply,neg_smul,← sub_eq_add_neg] at f
  exact sub_eq_zero.mp f.symm

end QINilpotent.PaperII.Higher
