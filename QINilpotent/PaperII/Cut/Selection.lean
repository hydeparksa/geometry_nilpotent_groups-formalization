module

public import QINilpotent.PaperII.Cut.Span

/-! The two cases differ only in which fixed horizontal and
second-layer directions are retained or set aside. -/
@[expose] public section
namespace QINilpotent.PaperII.Cut
open Module Filter Topology Set Metric Variation Adapted Homology Retract
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {x y : L} {r s : ℝ} {S R : Set ℝ} {P Q U M : Submodule ℝ L}
    {E : Submodule ℝ V} {v w : V}

structure Selection (H : Stratified e D i c) (A : L →L[ℝ] L) (E : Submodule ℝ V)
    (M U : Submodule ℝ L) : Prop where
  fix : ∀ v ∈ E, A (i v) = i v
  sub : ∀ v ∈ E, ∀ w ∈ E, e.ad (i v) (i w) ∈ M
  neutral : U ≤ eig A 0
  graded : FlagVolume.Graded H U
  clear : ∀ x ∈ U, H.first x ∈ E → H.layer 1 x ∈ M → x = 0
  abelian : ∀ x ∈ U, ∀ y ∈ U, e.ad x y = 0
  commutes : ∀ v ∈ E, ∀ y ∈ U, e.ad (i v) y = 0

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ L] in
theorem Selection.line (p : Selection H A E M U) (hv : v ∈ E) :
    FlagVolume.Stable e (U ⊔ ℝ ∙ i v) := by
  intro x hx y hy
  obtain ⟨x,hx',u,hu,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨y,hy',w,hw,rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [map_add e.ad,add_apply,map_add,map_add,map_smul e.ad,smul_apply,smul_apply,map_smul,
    map_smul,p.abelian _ hx' _ hy',p.commutes _ hv _ hy',ExpChart.ad_self H.smooth,
    ExpChart.ad_skew H.smooth x (i v),p.commutes _ hv _ hx']
  simp

theorem Selection.splitting (p : Selection H A E M U) (m : Realises H a A)
    (h : ∀ v, i v ∈ combined H A E M U)
    (k : ∀ v w, e.ad (i v) (i w) ∈ combined H A E M U)
    (esc : ∀ ⦃b B⦄, Realises H b B → E.map b.toLinearMap ≠ E →
      ∃ x ∈ left H A E M, x ≠ 0 ∧ B x ∈ right A U ∧ H.first (B x) = 0) :
    FlagVolume.Splitting H E (left H A E M) (right A U) where
  comp := ⟨separate (inf_le_left.trans inf_le_left) p.neutral
    (Submodule.disjoint_def.mpr (fun x hx hu => p.clear _ hu hx.1.2 hx.2)),
    codisjoint_iff.mpr (span m p.neutral h k)⟩
  left := graded_sup (graded_band m _) (graded_selected m E M)
  right := graded_sup (graded_band m _) p.graded
  sub := stable_sup m (fun _ hx _ hy => add_pos hx hy) (inf_le_left.trans inf_le_left)
    (stable_selected m p.sub)
  incl v hv := left_first (p.fix v hv) hv
  omit_stable v hv := by
    unfold right
    rw [sup_assoc]
    exact stable_sup m (fun _ hx _ hy => add_neg hx hy)
      (sup_le p.neutral ((Submodule.span_singleton_le_iff_mem _ _).mpr (fixed.mpr (p.fix _ hv))))
      (p.line hv)
  escapes := esc

end QINilpotent.PaperII.Cut
