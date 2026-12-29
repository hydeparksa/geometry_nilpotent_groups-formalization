module

public import QINilpotent.PaperII.Homology.Chains

/-! Weight subspaces of cycles and cocycles, together with the
annihilator of the homogeneous pairing. -/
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

omit [FiniteDimensional ℝ V] in
theorem ce_add (H : Stratified e D i c) (α β : Form L n) :
    ce e (α + β) = ce e α + ce e β := by
  cases n with
  | zero => rw [ce_scalar H,ce_scalar H,ce_scalar H,add_zero]
  | succ n =>
    apply ContinuousAlternatingMap.ext
    intro v
    simp only [add_apply,ce_apply H,terms,smul_add,Finset.sum_add_distrib,neg_add]

noncomputable def differential (H : Stratified e D i c) (n : ℕ) :
    Form L n →ₗ[ℝ] Form L (n+1) where
  toFun := ce e
  map_add' := ce_add H
  map_smul' t α := ce_smul t α

def cocycles (H : Stratified e D i c) (n j : ℕ) : Submodule ℝ (Form L n) where
  carrier := {α | Closed e α ∧ formWeight e D j α}
  zero_mem' := ⟨(differential H n).map_zero, fun r _ => by rw [smul_zero]; rfl⟩
  add_mem' := by
    rintro α β ⟨h,a⟩ ⟨k,b⟩
    refine ⟨(ce_add H α β).trans (by rw [show ce e α = 0 from h,show ce e β = 0 from k,zero_add]),?_⟩
    intro r hr
    rw [smul_add,← a r hr,← b r hr]
    rfl
  smul_mem' := by
    rintro t α ⟨h,a⟩
    refine ⟨(ce_smul t α).trans (by rw [show ce e α = 0 from h,smul_zero]),?_⟩
    intro r hr
    rw [smul_comm,← a r hr]
    rfl

def cycles (e : ExpChart G L) (D : Dilations G) (n j : ℕ) : Submodule ℝ (Chain L (n+1)) where
  carrier := {C | Cycle e C ∧ chainWeight e D j C}
  zero_mem' := ⟨fun _ => rfl,fun _ _ _ => (smul_zero _).symm⟩
  add_mem' := by
    rintro C E ⟨h,a⟩ ⟨k,b⟩
    refine ⟨fun α => (congrArg₂ (· + ·) (h α) (k α)).trans (zero_add _),?_⟩
    exact fun r hr β => (congrArg₂ (· + ·) (a r hr β) (b r hr β)).trans (smul_add _ _ _).symm
  smul_mem' := by
    rintro t C ⟨h,a⟩
    refine ⟨fun α => (congrArg (t • ·) (h α)).trans (smul_zero _),?_⟩
    exact fun r hr β => (congrArg (t • ·) (a r hr β)).trans (smul_comm _ _ _)

noncomputable def pairing (H : Stratified e D i c) (n j : ℕ) :
    Chain L (n+1) →ₗ[ℝ] Dual ℝ (cocycles H (n+1) j) where
  toFun C := C.toLinearMap.comp (cocycles H (n+1) j).subtype
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def boundaries (H : Stratified e D i c) (n j : ℕ) :=
  cycles e D n j ⊓ LinearMap.ker (pairing H n j)

omit [FiniteDimensional ℝ V] in
theorem annihilates {C : Chain L (n+1)} (b : C ∈ boundaries H n j)
    {α : Form L (n+1)} (h : Closed e α) (w : formWeight e D j α) : C α = 0 :=
  LinearMap.congr_fun (LinearMap.mem_ker.mp b.2) ⟨α,h,w⟩

noncomputable def pushChain (A : L →L[ℝ] L) (n : ℕ) :
    Chain L n →ₗ[ℝ] Chain L n where
  toFun C := C.comp (ContinuousAlternatingMap.compContinuousLinearMapCLM A)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [FiniteDimensional ℝ L] in
theorem push_apply (A : L →L[ℝ] L) (C : Chain L n) (α : Form L n) :
    pushChain A n C α = C (α.compContinuousLinearMap A) := rfl

omit [FiniteDimensional ℝ V] in
theorem push_cycle (m : Realises H a A) {C : Chain L (n+1)} (z : C ∈ cycles e D n j) :
    pushChain A (n+1) C ∈ cycles e D n j := by
  constructor
  · intro β
    rw [push_apply,← ce_pull H (bracket m)]
    exact z.1 _
  · intro r hr β
    have eq : (β.compContinuousLinearMap (D.linear e r)).compContinuousLinearMap A =
        (β.compContinuousLinearMap A).compContinuousLinearMap (D.linear e r) := by
      apply ContinuousAlternatingMap.ext
      intro v
      simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
        Function.comp_def,graded m hr]
    rw [push_apply,eq,push_apply]
    exact z.2 _ hr _

omit [FiniteDimensional ℝ V] in
theorem push_boundary (m : Realises H a A) {C : Chain L (n+1)} (b : C ∈ boundaries H n j) :
    pushChain A (n+1) C ∈ boundaries H n j := by
  refine ⟨push_cycle m b.1,LinearMap.mem_ker.mpr (LinearMap.ext fun α => ?_)⟩
  exact annihilates b (closed_pull m α.property.1) (weight_pull m α.property.2)

end QINilpotent.PaperII.Homology
