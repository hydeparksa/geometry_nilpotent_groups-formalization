module

public import QINilpotent.PaperII.Face.Carried

/-! A surviving leaf class has the required scalar and stabiliser
actions in the actual orthogonal representation on homology. -/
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

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ L] in
theorem supported_action {x : Chain L n} (h : x ∈ LinearMap.range (includeChain e i E n))
    (v : ∀ y ∈ leafSpace e i E, A y = B y) : pushChain A n x = pushChain B n x := by
  obtain ⟨y,rfl⟩ := h
  apply ContinuousLinearMap.ext
  intro α
  rw [Homology.push_apply,Homology.push_apply,includeChain,along_apply,along_apply]
  congr 1
  apply ContinuousAlternatingMap.ext
  intro u
  exact congrArg α (funext fun l => v _ (u l).property)

theorem flow_class (a : Retract.Witness H M E x) (g : X ∈ alg (fullGroup H.horizontal))
    (f : ∀ v ∈ E, X v = r • v) (s : ℝ) :
    pushChain (extend H (flow X s)) _ x.val = Real.exp (s*r)^j • x.val := by
  rw [supported_action a.supported (B:=D.linear e (Real.exp (s*r)))
    (fun _ m => flow_on_leaf H g f s m)]
  exact ContinuousLinearMap.ext (x.property.2 _ (Real.exp_pos _))

theorem carried (p : PolarGroup (fullGroup H.horizontal)) (h : Words e i c σ q)
    (m : M ≤ fullGroup H.horizontal) (a : Retract.Witness H M E x) :
    Carried (representation p h n j) M E j (classOf H (h.surjective H) n j x) := by
  refine ⟨mt (class_zero H (h.surjective H) x).mp a.live,a.positive,?_,?_⟩
  · rintro _ ⟨k,hk,rfl⟩ v
    obtain ⟨A,u⟩ := realisation (m (K_le _ hk))
    exact (same_class p h x u).mp (a.invariant k hk v A u)
  · intro X r g f
    apply scalar_derivative (j:=j)
    intro s
    obtain ⟨k,hk,t⟩ := (closed_full H).line g s
    have d := extend_realises H hk
    have e := flow_class a g f s
    rw [← t] at e ⊢
    rw [← class_equivariant p h d,← map_smul]
    exact congrArg _ (Subtype.ext e)

end QINilpotent.PaperII.Face
