module

public import QINilpotent.PaperII.Loss.Parameter

/-! Use the chosen complements in the local product. Conjugation
scales each complement, so the global orbit chart already has the
desired parameters. -/
@[expose] public section
namespace QINilpotent.PaperII.Loss
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}
    {W : Type*} [AddCommGroup W] [Module ℝ W] {j l z : W} {π : (T →ₗ[ℝ] ℝ) →ₗ[ℝ] W}
variable {d : System G T W}

noncomputable def System.slice (d : System G T W) : Submodule ℝ (V →L[ℝ] V) :=
  ⨆ j : d.indices, d.part j.val

theorem System.include_part (d : System G T W) (h : j ∈ d.indices) : d.part j ≤ d.slice :=
  le_iSup (fun j : d.indices => d.part j.val) ⟨j,h⟩

theorem System.slice_le (d : System G T W) : d.slice ≤ lowering G d.direction :=
  iSup_le fun j => d.part_lower j.property

theorem System.complement (d : System G T W) :
    lowering G d.direction ≤ d.slice ⊔ stabiliser G (d.row 0) := by
  apply iSup_le
  rintro ⟨α,v⟩ X x
  rw [map_neg,neg_pos] at v
  let j := d.label (-α)
  have f : 0 < d.height j := by unfold j; rw [d.eval,LinearMap.neg_apply]; exact neg_pos.mpr v
  have b := d.in_band x (rfl : d.label (-α) = j)
  by_cases q : j ∈ d.indices
  · obtain ⟨Y,y,Z,z,rfl⟩ := d.split b
    have s : Z ∈ stabiliser G (d.row 0) :=
      ⟨raising_le _ _ (d.to_lower f z.1),fun u m => by rw [z.2 u m]; exact Submodule.zero_mem _⟩
    exact Submodule.mem_sup.mpr ⟨_,d.include_part q y,_,s,rfl⟩
  refine Submodule.mem_sup_right ⟨x.1,fun u m => ?_⟩
  exact ((d.missing f q).le.trans bot_le) (d.first_row b m)

theorem System.valid (d : System G T W) : Slice G d.direction (d.row 0) d.slice where
  lower := d.slice_le
  spans := by
    have e : lowering G d.direction ⊔ stabiliser G (d.row 0) = alg G :=
      lowering_sum d.torus d.closed d.exposed
    rw [← e]
    exact le_antisymm (sup_le_sup_right d.slice_le _) (sup_le d.complement le_sup_right)
  stable := by
    intro X h s
    refine Submodule.iSup_induction _ (motive := fun Z => turn d.direction.val Z s ∈ d.slice)
      h ?_ ?_ ?_
    · intro a Y y
      rw [d.turn_band (d.part_le a.val y)]
      exact d.slice.smul_mem _ (d.include_part a.property y)
    · rw [turn,mul_zero,zero_mul]; exact Submodule.zero_mem _
    intro A B e f
    rw [turn,mul_add,add_mul]
    exact Submodule.add_mem _ e f

theorem System.chart (d : System G T W) :
    {F ∈ orbit G (d.row 0) | Transverse (d.row 0) F} =
      (fun X => push (exp X) (d.row 0)) '' (d.slice : Set _) :=
  d.valid.chart d.torus d.closed d.polar d.exposed

end QINilpotent.PaperII.Loss
