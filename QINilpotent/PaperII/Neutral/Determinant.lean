module

public import QINilpotent.PaperII.Neutral.Equivariance

/-! Equivariance of neutral homology, including the action on the positive determinant line. -/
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
    {B : L →L[ℝ] L}

theorem Resolution.homology_mk (h : Resolution e A M N p w) (H : Stratified e D i c)
    (C : cyclesOn H N n) :
    h.homology H n (Submodule.Quotient.mk C) = Submodule.Quotient.mk (h.onCycles H n C) := rfl

variable {U : Type*} [AddCommGroup U] [Module ℝ U]

theorem Resolution.equivariant (f : U →ₗ[ℝ] L) (b : Basis (Fin s) ℝ U)
    (h : Resolution e A M N (f ∘ b) w) (H : Stratified e D i c)
    (bm : Preserves e M B) (bn : Preserves e N B) (comm : Commute A B)
    (g : U →ₗ[ℝ] U) (hg : ∀ y, B (f y) = f (g y)) (u : homologyOn H N n) :
    bm.onMaximum H comm (∑ j, w j) (n+s) (h.homology H n u) =
      g.det • h.homology H n (bn.onHomology H n u) := by
  obtain ⟨C,rfl⟩ := Submodule.Quotient.mk_surjective _ u
  let D : cyclesOn H N n := ⟨pushChain B n C.val,bn.cycles H C.property⟩
  let E := h.onCycles H n C
  let F : maxCycles H M A (∑ j, w j) (n+s) :=
    ⟨pushChain B (n+s) E.val,bm.maximal H comm E.property⟩
  have eq : F = g.det • h.onCycles H n D := Subtype.ext (pile_action b f B g hg C.val)
  change (relations H M (maxCycles H M A (∑ j, w j) (n+s))).mkQ F =
    g.det • (relations H M (maxCycles H M A (∑ j, w j) (n+s))).mkQ (h.onCycles H n D)
  rw [eq,map_smul]

end QINilpotent.PaperII.Neutral
