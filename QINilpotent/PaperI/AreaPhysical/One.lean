module

public import QINilpotent.PaperI.AreaPhysical.Windows

/-! A basis of the inner space together with one extra letter suffices for any element of the derived space. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure
open PaperII

variable {A M : Type*} [Group A] [TopologicalSpace A]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {d : ExpChart A M} {J : Subgroup A} {N : Submodule ℝ M}
    {T : Action A (Hilbert μ)} {f : A → Hilbert μ} {α : M → Hilbert μ}
variable [IsTopologicalGroup A] [FiniteDimensional ℝ M] [IsProbabilityMeasure μ]
    {m : ℕ} (C : CentralFiltration d m) (mJ : d.matches J N)
    (P : Spatial T) (hs : T.Strong) (h : PhysicalRow d T J N f α)

include C mJ P hs h

theorem PhysicalRow.window {Z : M} (hZ : Z ∈ derived d N) :
    ∃ p q : ℕ → Hilbert μ, ReturnWindow d T Z 2 1 (α Z) p q := by
  let ι := Fin (finrank ℝ N)
  let B : Basis ι ℝ N := finBasis ℝ N
  let Y : Option ι → M
    | none => Z
    | some j => B j
  let a : Option ι → ℝ
    | none => 2
    | some _ => 1
  have inside : ∀ j, Y j ∈ N := by
    rintro (_|j)
    · exact derived_le C mJ hZ
    · exact (B j).property
  have span : N ≤ Submodule.span ℝ (Y '' {j | a j = 1}) := by
    intro x hx
    have eq := congrArg N.subtype (B.sum_repr ⟨x,hx⟩)
    rw [_root_.map_sum] at eq
    change N.subtype ⟨x,hx⟩ ∈ _
    rw [← eq]
    refine Submodule.sum_mem _ (fun j _ => ?_)
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨some j,rfl,rfl⟩)
  have weights : ∀ j, a j = 1 ∨ (a j = 2 ∧ Y j ∈ derived d N) := by
    rintro (_|j)
    · exact Or.inr ⟨rfl,hZ⟩
    · exact Or.inl rfl
  have pos : ∀ j, 0 < a j := by rintro (_|j) <;> simp [a]
  let V := Option ι → ℝ
  let F := Geometry.Free.model V (c := m+1) (Nat.succ_pos m)
  let v : Basis (Option ι) ℝ V := Pi.basisFun ℝ _
  let l := weighted_letters F.substitution v a pos
  have le : m ≤ m+1 := Nat.le_succ _
  obtain ⟨p,hp⟩ := h.windows C mJ P hs F.H v l (F.cont C le (v.constr ℝ Y))
    (F.letter C le v Y) inside span weights
  exact ⟨p,hp none rfl⟩

end QINilpotent.PaperI.Areas
