module

public import QINilpotent.PaperII.Rotations.Cases

/-! Paper II §12, mult:rotation. The two summands in each
of the first two rows form an internal direct sum. This
description also applies when the eigenvalues coincide. -/
@[expose] public section
namespace QINilpotent.PaperII.DoubleWall
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open Edge
open Rotations

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}
variable (d : Pair G D α)

structure Row {U Z : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z] (s : Rotations.System U Z)
    (P : Submodule ℝ (Module.End ℝ U)) (a b : ℝ) : Prop where
  full : s.image = s.normaliser
  image : s.image = P ⊔ LinearMap.range s.J
  direct : Disjoint P (LinearMap.range s.J)
  first : ∀ A ∈ P, s.D A = a • A
  second : ∀ A ∈ LinearMap.range s.J, s.D A = b • A

include d in
theorem Pair.pos : 0 < finrank ℝ (rootSpace G T (-α)) :=
  Submodule.one_le_finrank_iff.mpr d.short.2

theorem Pair.row_one (r : multiplicity G (α+α) = 1) :
    Row d.system d.system.primitive 2 (2 + (multiplicity G α : ℝ) / 2) := by
  obtain ⟨e,i⟩ := d.system.complex d.compatible d.pos r
  refine ⟨e,i,d.system.direct d.pos,fun A h => ?_,fun A h => ?_⟩
  · rw [d.system.primitive_eigen h]
    change (1 + (multiplicity G (α+α) : ℝ)) • A = _
    rw [r,Nat.cast_one,one_add_one_eq_two]
  · rw [d.system.clifford_eigen h]
    change (3 - (multiplicity G (α+α) : ℝ) + (multiplicity G α : ℝ) / 2) • A = _
    rw [r,Nat.cast_one,show (3:ℝ) - 1 = 2 by norm_num]

theorem Pair.row_three (r : multiplicity G (α+α) = 3) :
    Row d.system d.system.central 4 ((multiplicity G α : ℝ) / 2) := by
  obtain ⟨e,i⟩ := d.system.quaternionic d.compatible d.pos r (d.products r)
  have f := d.system.primitive_eq (show finrank ℝ (rootSpace G T (-(α+α))) ≠ 1 by
    change multiplicity G (α+α) ≠ 1; omega)
  refine ⟨e,i,f ▸ d.system.direct d.pos,fun A h => ?_,fun A h => ?_⟩
  · rw [← f] at h
    rw [d.system.primitive_eigen h]
    change (1 + (multiplicity G (α+α) : ℝ)) • A = _
    rw [r]
    norm_num
  · rw [d.system.clifford_eigen h]
    change (3 - (multiplicity G (α+α) : ℝ) + (multiplicity G α : ℝ) / 2) • A = _
    rw [r]
    norm_num

theorem Pair.row_seven (r : multiplicity G (α+α) = 7) (p : multiplicity G α = 8) :
    d.system.image = d.system.normaliser ∧ d.system.image = d.system.products ∧
      ∀ A ∈ d.system.products, d.system.D A = (4 : ℝ) • A := by
  have k := d.trivial_kernel r
  have e := d.system.seven d.compatible p r k
  exact ⟨e.1,e.2,fun _ h => d.system.seven_eigen p r k (d.system.products_le h)⟩

end QINilpotent.PaperII.DoubleWall
