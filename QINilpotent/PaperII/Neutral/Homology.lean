module

public import QINilpotent.PaperII.Neutral.Boundaries

/-! The neutral homology isomorphism after choosing the generator of the positive determinant line. -/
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

/-- The additive group structure on a subspace of chains, with the
additive monoid instance already used for continuous linear maps. -/
noncomputable scoped instance chainSubgroup (Z : Submodule ℝ (Chain L n)) : AddCommGroup Z :=
  Submodule.addCommGroup (R := ℝ) (M := Chain L n) Z

noncomputable def relations (H : Stratified e D i c) (M : Submodule ℝ L)
    (Z : Submodule ℝ (Chain L n)) := (boundsOn H M n).comap Z.subtype

noncomputable abbrev homologyOn (H : Stratified e D i c) (M : Submodule ℝ L) (n : ℕ) :=
  (cyclesOn H M n) ⧸ (relations H M (cyclesOn H M n))

noncomputable def maxCycles (H : Stratified e D i c) (M : Submodule ℝ L)
    (A : L →L[ℝ] L) (t : ℝ) (n : ℕ) := cyclesOn H M n ⊓ level A n t

noncomputable abbrev maxHomology (H : Stratified e D i c) (M : Submodule ℝ L)
    (A : L →L[ℝ] L) (t : ℝ) (n : ℕ) :=
  (maxCycles H M A t n) ⧸ (relations H M (maxCycles H M A t n))

namespace Resolution

variable (h : Resolution e A M N p w)
include h

noncomputable def onCycles (h : Resolution e A M N p w) (H : Stratified e D i c) (n : ℕ) :
    cyclesOn H N n ≃ₗ[ℝ] maxCycles H M A (∑ j, w j) (n+s) :=
  LinearEquiv.ofBijective
    (((pile n p).comp (cyclesOn H N n).subtype).codRestrict _
      fun C => (h.cycles H n).ge (Submodule.mem_map_of_mem C.property))
    (by
      constructor
      · intro B C eq
        exact Subtype.ext (pile_inj h.independent h.disjoint B.property.1 C.property.1
          (congrArg Subtype.val eq))
      · intro C
        obtain ⟨B,hB,eq⟩ := (h.cycles H n).le C.property
        exact ⟨⟨B,hB⟩,Subtype.ext eq⟩)

theorem onCycles_val (H : Stratified e D i c) (C : cyclesOn H N n) :
    (h.onCycles H n C).val = pile n p C.val := rfl

theorem onCycles_relations (H : Stratified e D i c) (n : ℕ) :
    (relations H N (cyclesOn H N n)).map (h.onCycles H n).toLinearMap =
      relations H M (maxCycles H M A (∑ j, w j) (n+s)) := by
  apply le_antisymm
  · rintro _ ⟨C,hC,rfl⟩
    exact (h.reflects H C.property.1).mpr hC
  · intro B hB
    obtain ⟨C,rfl⟩ := (h.onCycles H n).surjective B
    exact ⟨C,(h.reflects H C.property.1).mp hB,rfl⟩

noncomputable def homology (h : Resolution e A M N p w) (H : Stratified e D i c) (n : ℕ) :
    homologyOn H N n ≃ₗ[ℝ] maxHomology H M A (∑ j, w j) (n+s) :=
  Submodule.Quotient.equiv _ _ (h.onCycles H n) (h.onCycles_relations H n)

end Resolution

end QINilpotent.PaperII.Neutral
