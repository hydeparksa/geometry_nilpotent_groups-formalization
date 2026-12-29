module

public import QINilpotent.PaperII.FlagVolume.Miss

/-! Whenever the transported subspace contains the omitted
direction the adjugate identity gives a parallel contraction. This
holds even when projection onto the original subspace is singular. -/
@[expose] public section
namespace QINilpotent.PaperII.FlagVolume
open Module Filter Topology Set Metric Variation Adapted Forms Homology
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {K P Q : Submodule ℝ L} {x y z : L} {α : Form L n} {q : ℕ}
    {v : V} {u : Basis (Fin (n+1)) ℝ P} {d : Fin (n+1) → ℕ}
    [FiniteDimensional ℝ V] {E F : Submodule ℝ V}
    {a' : V ≃ₗ[ℝ] V} {U : L →L[ℝ] L} {C : Chain L (n+1)}

structure Splitting (H : Stratified e D i c) (E : Submodule ℝ V) (P Q : Submodule ℝ L) : Prop where
  comp : IsCompl P Q
  left : Graded H P
  right : Graded H Q
  sub : Stable e P
  incl : ∀ v ∈ E, i v ∈ P
  omit_stable : ∀ v ∈ E, Stable e (Q ⊔ ℝ ∙ i v)
  escapes : ∀ ⦃a A⦄, Realises H a A → E.map a.toLinearMap ≠ E →
    ∃ x ∈ P, x ≠ 0 ∧ A x ∈ Q ∧ H.first (A x) = 0

omit [FiniteDimensional ℝ V] in
theorem hit (H : Stratified e D i c) (h : IsCompl P Q) (u : Basis (Fin (n+1)) ℝ P)
    (m : i v ∈ P) (X : P →L[ℝ] L) (x : P) (eq : X x = i v) :
    b H (simple (X ∘ u)) (omitForm h u ⟨i v,m⟩) = ((proj h).comp X).det • v := by
  let Y : P := ⟨i v,m⟩
  have t : Y = (proj h).comp X x := by
    rw [ContinuousLinearMap.comp_apply,eq]
    exact (proj_left h Y).symm
  rw [b,omitForm,Assignment.volume_contraction]
  change H.first (X (cofactor u _ Y)) = _
  rw [t,cofactor_mul,map_smul,eq,map_smul,H.first_incl]

theorem Splitting.parallel (s : Splitting H E P Q) (u : Basis (Fin (n+1)) ℝ P)
    (hv : v ∈ E) (m : Realises H a A) :
    ∃ r : ℝ, b H (pushChain A _ (simple (P.subtypeL ∘ u)))
        (omitForm s.comp u ⟨i v,s.incl v hv⟩) = r • v ∧
      (r ≠ 0 → E.map a.toLinearMap = E) := by
  let X := A.comp P.subtypeL
  have eq : pushChain A _ (simple (P.subtypeL ∘ u)) = simple (X ∘ u) := rfl
  rw [eq]
  by_cases k : E.map a.toLinearMap = E
  · obtain ⟨w,hw,t⟩ := (show v ∈ E.map a.toLinearMap from k.symm ▸ hv)
    have id : X ⟨i w,s.incl w hw⟩ = i v :=
      ((Retract.lifts m).first w).trans (congrArg i t)
    exact ⟨_,hit H s.comp u _ X _ id,fun _ => k⟩
  obtain ⟨x,hx,nx,h,z⟩ := s.escapes m k
  refine ⟨0,?_,fun ne => (ne rfl).elim⟩
  rw [zero_smul]
  exact miss H u X (kills _ _ _) ⟨x,hx⟩ (fun t => nx (congrArg Subtype.val t))
    (Submodule.mem_sup_left h) z

end QINilpotent.PaperII.FlagVolume
