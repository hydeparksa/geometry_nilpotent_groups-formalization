module

public import QINilpotent.PaperII.Neutral.Homology

/-! Endomorphisms of a subalgebra and the induced maps on cycles modulo boundaries. -/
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

structure Preserves (e : ExpChart G L) (M : Submodule ℝ L) (B : L →L[ℝ] L) : Prop where
  lie : ∀ x y, B (e.ad x y) = e.ad (B x) (B y)
  maps : ∀ x ∈ M, B x ∈ M

namespace Preserves

variable (b : Preserves e M B)
include b

theorem boundary (H : Stratified e D i c) (E : Chain L (n+1)) :
    boundaryMap H n (pushChain B _ E) = pushChain B _ (boundaryMap H n E) := by
  apply ContinuousLinearMap.ext
  intro a
  rw [Homology.push_apply,boundary_apply,boundary_apply,Homology.push_apply,ce_pull H b.lie]

theorem bounds (H : Stratified e D i c) (hc : C ∈ boundsOn H M n) :
    pushChain B n C ∈ boundsOn H M n := by
  obtain ⟨E,hE,rfl⟩ := hc
  exact ⟨_,push_part b.maps hE,b.boundary H E⟩

theorem cycles (H : Stratified e D i c) (hc : C ∈ cyclesOn H M n) :
    pushChain B n C ∈ cyclesOn H M n := by
  refine ⟨push_part b.maps hc.1,?_⟩
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    apply closed_succ.mpr
    rw [b.boundary H,closed_succ.mp hc.2,map_zero]

theorem maximal (H : Stratified e D i c) (h : Commute A B) (hc : C ∈ maxCycles H M A t n) :
    pushChain B n C ∈ maxCycles H M A t n := by
  refine ⟨b.cycles H hc.1,eigen.mpr ?_⟩
  change pushChain (A * B) n C = _
  rw [h.eq]
  exact (congrArg (pushChain B n) (eigen.mp hc.2)).trans (map_smul _ _ _)

noncomputable def act (b : Preserves e M B) (H : Stratified e D i c)
    (Z : Submodule ℝ (Chain L n)) (z : ∀ ⦃C⦄, C ∈ Z → pushChain B n C ∈ Z) :
    End ℝ (Z ⧸ relations H M Z) :=
  Submodule.mapQ _ _ (((pushChain B n).comp Z.subtype).codRestrict Z (fun C => z C.property))
    (fun _ hc => b.bounds H hc)

noncomputable def onHomology (b : Preserves e M B) (H : Stratified e D i c) (n : ℕ) :
    End ℝ (homologyOn H M n) :=
  b.act H (cyclesOn H M n) fun _ => b.cycles H

noncomputable def onMaximum (b : Preserves e M B) (H : Stratified e D i c)
    (h : Commute A B) (t : ℝ) (n : ℕ) : End ℝ (maxHomology H M A t n) :=
  b.act H (maxCycles H M A t n) fun _ => b.maximal H h

end Preserves

end QINilpotent.PaperII.Neutral
