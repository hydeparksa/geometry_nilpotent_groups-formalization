module

public import QINilpotent.PaperII.Neutral.Representative

/-! The maximal subcomplex represents the whole maximal eigenspace on homology. -/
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

noncomputable def classOn (H : Stratified e D i c) (M : Submodule ℝ L) (n : ℕ) :
    cyclesOn H M n →ₗ[ℝ] homologyOn H M n := (relations H M (cyclesOn H M n)).mkQ

theorem classOn_zero (E : cyclesOn H M n) : classOn H M n E = 0 ↔ E.val ∈ boundsOn H M n :=
  Submodule.Quotient.mk_eq_zero _

theorem classOn_surjective (H : Stratified e D i c) (M : Submodule ℝ L) (n : ℕ) :
    Function.Surjective (classOn H M n) := Submodule.Quotient.mk_surjective _

theorem eigenclass (m : Preserves e M A) (E : cyclesOn H M n) (r : ℝ) :
    m.onHomology H n (classOn H M n E) = r • classOn H M n E ↔
      pushChain A n E.val + (-r) • E.val ∈ boundsOn H M n := by
  let F : cyclesOn H M n := ⟨_,m.cycles H E.property⟩
  have eq := classOn_zero (F + (-r) • E)
  rw [map_add,map_smul,neg_smul,← sub_eq_add_neg,sub_eq_zero] at eq
  exact eq

noncomputable def includeMax (H : Stratified e D i c) (M : Submodule ℝ L)
    (A : L →L[ℝ] L) (t : ℝ) (n : ℕ) :
    maxHomology H M A t n →ₗ[ℝ] homologyOn H M n :=
  Submodule.mapQ _ _ (Submodule.inclusion (show maxCycles H M A t n ≤ cyclesOn H M n
    from inf_le_left)) (fun _ hx => hx)

theorem includeMax_injective (H : Stratified e D i c) (M : Submodule ℝ L)
    (A : L →L[ℝ] L) (t : ℝ) (n : ℕ) : Function.Injective (includeMax H M A t n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u
  obtain ⟨E,rfl⟩ := Submodule.Quotient.mk_surjective _ u
  exact fun h => (Submodule.Quotient.mk_eq_zero _).mpr
    ((classOn_zero (H := H) (M := M) ⟨_,E.property.1⟩).mp h)

theorem Resolution.range_max (h : Resolution e A M N p w) (H : Stratified e D i c)
    (m : Preserves e M A) (hs : FlagVolume.Stable e M) (n : ℕ) :
    LinearMap.range (includeMax H M A (∑ j, w j) (n+s)) =
      (m.onHomology H (n+s)).eigenspace (Real.exp (∑ j, w j)) := by
  apply le_antisymm
  · rintro _ ⟨u,rfl⟩
    obtain ⟨E,rfl⟩ := Submodule.Quotient.mk_surjective _ u
    let B : cyclesOn H M (n+s) := ⟨E.val,E.property.1⟩
    apply End.mem_eigenspace_iff.mpr
    apply (eigenclass m B _).mpr
    change pushChain A _ E.val + _ ∈ boundsOn H M (n+s)
    rw [eigen.mp E.property.2]
    change Real.exp (∑ j, w j) • B.val + _ ∈ boundsOn H M (n+s)
    rw [← add_smul,add_neg_cancel,zero_smul]
    exact Submodule.zero_mem _
  · intro u hu
    obtain ⟨E,rfl⟩ := classOn_surjective H M (n+s) u
    obtain ⟨B,hB,D,hD,eq⟩ := h.representative H m hs E.property
      ((eigenclass m E _).mp (End.mem_eigenspace_iff.mp hu))
    let F : maxCycles H M A (∑ j, w j) (n+s) := ⟨B,hB⟩
    let Z : cyclesOn H M (n+s) := ⟨D,bounds_le H hs _ hD⟩
    refine ⟨Submodule.Quotient.mk F,?_⟩
    rw [show E = (⟨B,hB.1⟩ : cyclesOn H M (n+s)) + Z from Subtype.ext eq,
      map_add,(classOn_zero Z).mpr hD,add_zero]
    rfl

end QINilpotent.PaperII.Neutral
