module

public import QINilpotent.PaperII.Representation.Nonnegative

/-! The action on invariant forms commutes with the differential and
the dilations. These identities use only the ambient graded automorphism. -/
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
theorem realisation (m : a ∈ fullGroup H.horizontal) : ∃ A, Realises H a A := by
  obtain ⟨U,hu⟩ := m
  exact ⟨e.logHom e U.toMonoidHom hu.1.cont, U, hu, e.exp_logHom _ _ _⟩

omit [FiniteDimensional ℝ V] in
theorem graded (m : Realises H a A) {r : ℝ} (hr : 0 < r) (v : L) :
    D.linear e r (A v) = A (D.linear e r v) := by
  obtain ⟨U,hu,f⟩ := m
  apply e.exp.injective
  rw [D.linear_exp e hr,f,f,D.linear_exp e hr,hu.1.graded r hr]

omit [FiniteDimensional ℝ V] in
theorem bracket (m : Realises H a A) (v w : L) :
    A (e.ad v w) = e.ad (A v) (A w) := by
  obtain ⟨U,hu,f⟩ := m
  have eq : A = e.logHom e U.toMonoidHom hu.1.cont :=
    ContinuousLinearMap.ext fun x => e.exp.injective ((f x).trans (e.exp_logHom e U.toMonoidHom hu.1.cont x).symm)
  rw [eq]
  exact ExpChart.logHom_ad H.smooth H.smooth _ _ _ _

omit [FiniteDimensional ℝ V] in
theorem ce_pull_between {G' M W : Type*} [Group G'] [MetricSpace G'] [IsTopologicalGroup G']
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {d : ExpChart G' M} {f : W →ₗ[ℝ] M} {D' : Dilations G'} {c' : ℕ}
    (H : Stratified e D i c) (K : Stratified d D' f c') {A : L →L[ℝ] M}
    (h : ∀ v w, A (e.ad v w) = d.ad (A v) (A w)) (α : Form M n) :
    ce e (α.compContinuousLinearMap A) = (ce d α).compContinuousLinearMap A := by
  cases n with
  | zero =>
    rw [ce_scalar H,ce_scalar K]
    rfl
  | succ n =>
    apply ContinuousAlternatingMap.ext
    intro v
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,ce_apply K,ce_apply H]
    apply congrArg Neg.neg
    unfold terms
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    apply congrArg (_ • ·)
    apply congrArg α
    funext l
    cases l using Fin.cases with
    | zero => simp [h]
    | succ l => simp [Fin.removeNth]

omit [FiniteDimensional ℝ V] in
theorem ce_pull (H : Stratified e D i c)
    (h : ∀ v w, A (e.ad v w) = e.ad (A v) (A w)) (α : Form L n) :
    ce e (α.compContinuousLinearMap A) = (ce e α).compContinuousLinearMap A :=
  ce_pull_between H H h α

omit [FiniteDimensional ℝ V] in
theorem closed_pull (m : Realises H a A) {α : Form L n} (h : Closed e α) :
    Closed e (α.compContinuousLinearMap A) := by
  unfold Closed at *
  rw [ce_pull H (bracket m),h]
  rfl

omit [FiniteDimensional ℝ V] in
theorem weight_pull (m : Realises H a A) {α : Form L n} (h : formWeight e D j α) :
    formWeight e D j (α.compContinuousLinearMap A) :=
  fun _ hr => h.scale hr (graded m hr)

end QINilpotent.PaperII.Homology
