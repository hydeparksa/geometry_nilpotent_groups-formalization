module

public import QINilpotent.PaperII.Face.Line

/-! At a singular limit the word representation still acts on
chains by substitution. In weight at least two the projection onto
any exposed line annihilates the entire homology space. -/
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
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {x : cycles e D n j}

theorem action_limit (p : PolarGroup (fullGroup H.horizontal)) (h : Words e i c σ q)
    (m : P ∈ closure (operators (fullGroup H.horizontal))) (v : classes H q n j) :
    chain q (n+1) ((representation p h n j).act P v).val =
      pushChain (extend H P) (n+1) (chain q (n+1) v.val) := by
  apply ContinuousLinearMap.ext
  intro α
  let ρ := representation p h n j
  have a : Continuous (fun Q => chain q (n+1) (ρ.act Q v).val α) :=
    (liftForm q (n+1) α).continuous_of_finiteDimensional.comp
      (continuous_subtypeVal.comp (ρ.vector_cont v))
  have b : Continuous (fun Q => pushChain (extend H Q) (n+1) (chain q (n+1) v.val) α) := by
    have d : Continuous (fun A : L →L[ℝ] L => α.compContinuousLinearMap A) :=
      (smooth_pull (contDiff_const (c := α)) contDiff_id).continuous
    exact (chain q (n+1) v.val).continuous.comp (d.comp (extend_cont H))
  refine Set.EqOn.closure ?_ a b m
  rintro _ ⟨k,hk,rfl⟩
  exact DFunLike.congr_fun (class_action p h (extend_realises H hk) v) α

theorem projection_zero (p : PolarGroup (fullGroup H.horizontal)) (h : Words e i c σ q)
    (hj : 2 ≤ j) (m : P ∈ closure (operators (fullGroup H.horizontal)))
    (d : finrank ℝ E ≤ 1) (a : ∀ x, P x ∈ E) (v : classes H q n j) :
    (representation p h n j).act P v = 0 := by
  obtain ⟨R,k,l⟩ := corestrict H E (extend_lift H m) a
  let x := chain q (n+1) v.val
  have w : x ∈ cycles e D n j := v.property.1
  have z := line_zero (H.leaf E) d hj (k.weight w.2)
  have he : pushChain (extend H P) (n+1) x = includeChain e i E _ (Retract.along R _ x) := by
    apply ContinuousLinearMap.ext
    intro α
    rw [Homology.push_apply,includeChain,along_apply,along_apply]
    congr 1
    apply ContinuousAlternatingMap.ext
    intro u
    exact congrArg α (funext fun q => (l (u q)).symm)
  apply evaluate_injective H q n j
  rw [map_zero]
  change pairing H n j (chain q (n+1) ((representation p h n j).act P v).val) = 0
  rw [action_limit p h m,he,z,map_zero,map_zero]

end QINilpotent.PaperII.Face
