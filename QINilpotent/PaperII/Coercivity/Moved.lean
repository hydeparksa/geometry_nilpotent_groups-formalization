module

public import QINilpotent.PaperII.Coercivity.Criterion

/-! Criterion (1) on homogeneous cycles, independently of any
particular inner product on homology. Movement by a derived flow is
equivalent to non-zero infinitesimal action. -/
@[expose] public section
namespace QINilpotent.PaperII.Coercivity
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Homology Detection Cartan
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L}
    {M : Subgroup (V ≃ₗ[ℝ] V)}

def fixedClass (H : Stratified e D i c) (M : Subgroup (V ≃ₗ[ℝ] V)) (C : cycles e D n j) :=
  ∀ a ∈ K M, ∀ A, Realises H a A → pushChain A _ C.val - C.val ∈ boundaries H n j

def movedClass (H : Stratified e D i c) (C : cycles e D n j) :=
  ∃ X ∈ derived (alg (fullGroup H.horizontal)), ∃ t a A, operator a = flow X t ∧
    Realises H a A ∧ pushChain A _ C.val - C.val ∉ boundaries H n j

def fixedTest (H : Stratified e D i c) (M : Subgroup (V ≃ₗ[ℝ] V)) :=
  ∃ (n j : ℕ) (C : cycles e D n j), fixedClass H M C ∧ movedClass H C

variable (p : PolarGroup (fullGroup H.horizontal)) (h : Words e i c σ q)
    (C : cycles e D n j)

theorem same_class (r : Realises H a A) :
    pushChain A _ C.val - C.val ∈ boundaries H n j ↔
      (representation p h n j).act (operator a) (classOf H (h.surjective H) n j C) =
        classOf H (h.surjective H) n j C := by
  let Y : cycles e D n j := ⟨pushChain A _ C.val,push_cycle r C.property⟩
  rw [← class_equivariant p h r C,← (evaluate_injective H q n j).eq_iff,class_eval,class_eval]
  have sub : Y.val - C.val ∈ cycles e D n j := (cycles e D n j).sub_mem
    (x := Y.val) (y := C.val) Y.property C.property
  change Y.val - C.val ∈ boundaries H n j ↔ pairing H n j Y.val = pairing H n j C.val
  rw [← sub_eq_zero,← map_sub]
  exact ⟨fun m => m.2,fun m => ⟨sub,m⟩⟩

theorem fixed_iff (s : NormalBetween (fullGroup H.horizontal) M) :
    fixedClass H M C ↔ Fixed (representation p h n j) M (classOf H (h.surjective H) n j C) := by
  constructor
  · rintro f _ ⟨a,ma,rfl⟩
    obtain ⟨A,r⟩ := realisation (s.upper (K_le _ ma))
    exact (same_class p h C r).mp (f a ma _ r)
  · intro f a ma A r
    exact (same_class p h C r).mpr (f (mem_operators.mpr ma))

theorem moved_iff : movedClass H C ↔ ∃ X ∈ derived (alg (fullGroup H.horizontal)),
    (representation p h n j).d X (classOf H (h.surjective H) n j C) ≠ 0 := by
  have hg := closed_full H
  constructor
  · rintro ⟨X,x,t,a,A,m,r,b⟩
    refine ⟨X,x,fun z => b ((same_class p h C r).mpr ?_)⟩
    rw [m,(representation p h n j).fixes hg ((closed_alg hg).ideal.le x) z]
  · rintro ⟨X,x,nz⟩
    by_contra f
    apply nz
    apply kills_of_constant
    intro t
    obtain ⟨a,ma,m⟩ := hg.line ((closed_alg hg).ideal.le x) t
    obtain ⟨A,r⟩ := realisation (H := H) ma
    rw [← m]
    exact (same_class p h C r).mp (by_contra fun b => f ⟨X,x,t,a,A,m,r,b⟩)

theorem detects_iff (s : NormalBetween (fullGroup H.horizontal) M) :
    fixedTest H M ↔ ∃ n j, Detects (representation p h n j) M := by
  constructor
  · rintro ⟨n,j,C,f,d⟩
    exact ⟨n,j,_,(fixed_iff p h C s).mp f,(moved_iff p h C).mp d⟩
  · rintro ⟨n,j,v,f,d⟩
    obtain ⟨C,rfl⟩ := class_surjective H (h.surjective H) n j v
    exact ⟨n,j,C,(fixed_iff p h C s).mpr f,(moved_iff p h C).mpr d⟩

end QINilpotent.PaperII.Coercivity
