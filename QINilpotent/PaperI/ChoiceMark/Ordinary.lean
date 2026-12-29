module

public import QINilpotent.PaperI.ChoiceMark.Intrinsic

/-! The original second marking on individual cuts, for the primitive picked by any common sequence. -/
@[expose] public section
namespace QINilpotent.PaperI.Choices
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace
open Mark

universe u
variable {G : Type*} [Group G] {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} [CompleteSpace E] {M N : Space S} {x y : E}
variable [TopologicalSpace G] {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {Y : L} {hS : S.Strong}
variable [IsTopologicalGroup G]
variable {W : Type*} [AddCommGroup W] [Module ℝ W]
variable {U : Type*} [AddCommGroup U] [Module ℝ U] {F D : Space S → W}
variable {p q : Space S → Values U E}
variable [FiniteDimensional ℝ U] (β : U →ₗ[ℝ] U →ₗ[ℝ] W)
variable {α : L →ₗ[ℝ] Values U E} {P : ℕ → Space S} (hP : Common e P)

theorem cons (hm : Admissible e M) (hP : Common e P) :
    Common e (fun n => Nat.casesOn n M P) := by
  refine ⟨?_,fun x => (tendsto_add_atTop_iff_nat 1).mp (hP.strong x)⟩
  rintro (_|j)
  · exact hm
  exact hP.cut j

variable [FiniteDimensional ℝ W] [FiniteDimensional ℝ L]

omit [FiniteDimensional ℝ L] in
theorem Entry.value_on (d : Entry e S W) (Λ : Dual ℝ (ℕ → ℝ)) (correct : Extends Λ)
    (l : Dual ℝ W) :
    l (d.value P Λ) = Λ (fun n => l (d.constant + d.field (P n))) := by
  have b := correct (fun _ => l d.constant) _ tendsto_const_nhds
  rw [d.eval,← b]
  simp only [map_add]
  exact (map_add Λ (fun _ => l d.constant) (fun n => l (d.field (P n)))).symm

theorem ordinary (A : Exhaustion e S) (B : L →ₗ[ℝ] W)
    (solve : ∀ R : ℕ → Space S, Common e R →
      ∃ z : ℕ → Values U E, ∀ j, Plain e (R j) α (z j)) :
    ∃ d : Entry e S (L →ₗ[ℝ] W), ∀ (R : ℕ → Space S), Common e R →
      ∀ z : ℕ → Values U E, (∀ j, Plain e (R j) α (z j)) →
      ∀ Λ : Dual ℝ (ℕ → ℝ), Extends Λ → ∀ a (l : Dual ℝ W),
        l (d.value R Λ a) = Λ (fun j => l (marking B β (z j) α a)) := by
  have any (M : Space S) (hm : Admissible e M) : ∃ z, Plain e M α z := by
    obtain ⟨z,hz⟩ := solve _ (cons hm A.common)
    exact ⟨z 0,hz 0⟩
  obtain ⟨p,hp,h⟩ := plain_compatible any
  let d : Entry e S (L →ₗ[ℝ] W) :=
    ⟨B,fun M => (1/2 : ℝ) • (pair β (p M)).comp α,Readable.linear
      (fun a => Readable.smul _ (hp.pair_fixed β (α a)))⟩
  refine ⟨d,fun R hR z hz Λ correct a l => ?_⟩
  have eq (j : ℕ) := (h (R j) (hR.cut j)).unique (hz j) (hR.cut j)
  simp_rw [← eq]
  exact d.value_on Λ correct (l.comp (LinearMap.applyₗ a))

end QINilpotent.PaperI.Choices
