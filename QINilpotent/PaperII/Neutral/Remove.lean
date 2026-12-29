module

public import QINilpotent.PaperII.Neutral.Construction

/-! Removing lower weights from a representative of an eigenclass. -/
@[expose] public section
namespace QINilpotent.PaperII.Neutral
open Module Forms Homology Cut Set
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {m n s : ℕ} {x y : L} {M N P : Submodule ℝ L}
    {C : Chain L n} {u : Fin n → L} {p : Fin s → L}
    {G V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    {A : L →L[ℝ] L} {r t : ℝ} {w : Fin s → ℝ} {W : Submodule ℝ L}

theorem spectral_remove {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    (f : End ℝ U) (l : ℝ) (R S : Submodule ℝ U)
    (fr : ∀ x ∈ R, f x ∈ R) (fs : ∀ x ∈ S, f x ∈ S)
    (dis : Disjoint R (f.eigenspace l)) {x : U} (hx : x ∈ R) (hb : f x + (-l) • x ∈ S) :
    x ∈ S := by
  rw [neg_smul,← sub_eq_add_neg] at hb
  let g := f - l • LinearMap.id
  have gr (x : U) (h : x ∈ R) : g x ∈ R := R.sub_mem (fr x h) (R.smul_mem l h)
  have gs (x : U) (h : x ∈ S) : g x ∈ S := S.sub_mem (fs x h) (S.smul_mem l h)
  have kernel (y : U) (hy : y ∈ R) (k : g y = 0) : y = 0 :=
    Submodule.disjoint_def.mp dis y hy (End.mem_eigenspace_iff.mpr (sub_eq_zero.mp k))
  let T := R ⊓ S
  let a := g.restrict (p := T) (q := T) (fun y hy => ⟨gr y hy.1,gs y hy.2⟩)
  have hi : Function.Injective a := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro z hz
    exact Subtype.ext (kernel z z.property.1 (congrArg Subtype.val hz))
  obtain ⟨z,hz⟩ := LinearMap.surjective_of_injective hi ⟨g x,gr x hx,hb⟩
  have eq := kernel (z-x) (R.sub_mem z.property.1 hx) (by
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg Subtype.val hz))
  exact sub_eq_zero.mp eq ▸ z.property.2

theorem remove_level {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] (f : U →L[ℝ] U) (t : ℝ) (S : Submodule ℝ U)
    (fs : ∀ x ∈ S, f x ∈ S) {x : U} (hx : x ∈ band f (Iio t))
    (h : f x + (-Real.exp t) • x ∈ S) : x ∈ S := by
  refine spectral_remove f.toLinearMap (Real.exp t) (band f (Iio t)) S ?_ fs ?_ hx h
  · intro y hy
    refine band_induction (motive := fun D => f D ∈ band f (Iio t)) hy ?_ ?_ ?_
    · intro r hr D hd
      rw [mem_eig.mp hd]
      exact Submodule.smul_mem _ _ (in_band hr hd)
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro B D hb hd
      rw [map_add]
      exact Submodule.add_mem _ hb hd
  · exact (band_disjoint _ (Iio_disjoint_Ici le_rfl)).mono_right (in_band le_rfl)

theorem remove_low (m : Preserves e M A) (H : Stratified e D i c)
    (hC : C ∈ levels A n (Iio t))
    (h : pushChain A n C + (-Real.exp t) • C ∈ boundsOn H M n) : C ∈ boundsOn H M n := by
  refine remove_level (U := Chain L n) (action A n) t (boundsOn H M n) ?_ (x := C) ?_ ?_
  · intro x hx
    rw [show action A n x = pushChain A n x from rfl]
    exact m.bounds H hx
  · exact hC
  · rw [show action A n C = pushChain A n C from rfl]
    exact h

end QINilpotent.PaperII.Neutral
