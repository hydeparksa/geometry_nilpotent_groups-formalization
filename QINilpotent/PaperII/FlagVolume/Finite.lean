module

public import QINilpotent.PaperII.FlagVolume.Transport

/-! A finite spanning subset of the transported chains detects
every non-zero contraction. This dispenses with a finiteness assumption
on the orbit of the larger subspace. -/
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

omit [FiniteDimensional ℝ V] in
theorem nonzero_of_span (H : Stratified e D i c) (A : L →L[ℝ] L) (α : Form L n)
    {t : Set (Chain L (n+1))} (h : C ∈ Submodule.span ℝ t)
    (ne : b H (pushChain A _ C) α ≠ 0) : ∃ z ∈ t, b H (pushChain A _ z) α ≠ 0 := by
  by_contra! hz
  apply ne
  apply H.injective
  apply form_sep
  intro ξ
  rw [b_eq,map_zero,map_zero]
  let β := wedge (ξ.comp (H.layer 0).toContinuousLinearMap) α
  let f : Chain L (n+1) →ₗ[ℝ] ℝ :=
    { toFun := fun z => pushChain A _ z β
      map_add' := by intros; rw [map_add]; rfl
      map_smul' := by intros; rw [map_smul]; rfl }
  suffices Submodule.span ℝ t ≤ LinearMap.ker f from LinearMap.mem_ker.mp (this h)
  apply Submodule.span_le.mpr
  intro z hzt
  apply LinearMap.mem_ker.mpr
  change pushChain A _ z (wedge (ξ.comp (H.layer 0).toContinuousLinearMap) α) = 0
  rw [← b_eq,hz z hzt,map_zero,map_zero]

def Tests (H : Stratified e D i c) (E F : Submodule ℝ V) (v : V) (α : Form L n)
    (t : Finset (Chain L (n+1))) : Prop :=
  ∀ ⦃a A⦄, Realises H a A →
    (∀ z ∈ t, ∃ r : ℝ, b H (pushChain A _ z) α = r • v) ∧
    (F.map a.toLinearMap = E ↔ ∃ z ∈ t, b H (pushChain A _ z) α ≠ 0)

theorem finite_span {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (t : Set W) : ∃ u : Finset W, ↑u ⊆ t ∧ Submodule.span ℝ t = Submodule.span ℝ ↑u :=
  (Submodule.fg_span_iff_fg_span_finset_subset (R := ℝ) t).mp
    (Module.Finite.iff_fg.mp inferInstance)

theorem Splitting.finite (s : Splitting H E P Q) (F : Submodule ℝ V)
    (hv : v ∈ E) (ne : v ≠ 0) : ∃ (n q : ℕ) (α : Form L n) (t : Finset (Chain L (n+1))),
      Closed e α ∧ formWeight e D q α ∧ (∀ z ∈ t, z ∈ cycles e D n (q+1)) ∧ Tests H E F v α t := by
  have iv : i v ≠ 0 := fun k => ne (H.injective (k.trans (map_zero i).symm))
  have ip := s.incl v hv
  obtain ⟨n,u,d,hu⟩ := s.left.basis (fun h => iv ((Submodule.mem_bot ℝ).mp (h ▸ ip)))
  have pos : 0 < ∑ a, (d a+1) := Finset.sum_pos (fun _ _ => Nat.succ_pos _) Finset.univ_nonempty
  obtain ⟨q,hq⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  let C := simple (P.subtypeL ∘ u)
  have hc : C ∈ cycles e D n (q+1) :=
    ⟨cycle H s.sub u d hu,by rw [← Nat.succ_eq_add_one q,← hq]; exact weight H u d hu⟩
  let S := family H E F C
  obtain ⟨t,sub,span⟩ := finite_span S
  have wt := form_weight s.comp s.left s.right hu ip hq
  refine ⟨n,q,_,t,form_closed s.comp s.right ip iv (s.omit_stable v hv) wt,wt,
    fun z hz => FlagVolume.transported (sub hz) hc,?_⟩
  intro a A m
  refine ⟨fun z hz => (s.transported u hv m (sub hz)).imp (fun _ h => h.1),?_,?_⟩
  · intro f
    obtain ⟨z,hz,eq⟩ := inverse_member m f C
    exact nonzero_of_span H A _ (C := z) (by rw [← span]; exact Submodule.subset_span hz)
      (by rw [eq,initial]; exact ne)
  · rintro ⟨z,hz,k⟩
    obtain ⟨r,eq,nz⟩ := s.transported u hv m (sub hz)
    exact nz (by intro h; rw [eq,h,zero_smul] at k; contradiction)

end QINilpotent.PaperII.FlagVolume
