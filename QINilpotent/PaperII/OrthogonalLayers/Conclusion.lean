module

public import QINilpotent.PaperII.OrthogonalLayers.System

/-! Paper II §13, split:layers. Both conclusions identify all positive layers, with addition of degrees and matrix bracket through Identification.bracket. -/
@[expose] public section
namespace QINilpotent.PaperII.OrthogonalModel
open Module Set LieAlgebra
open Serre PeriodicModel
open scoped RealInnerProductSpace

variable {ι V : Type*} [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {A : Datum ι} {o : ι} {i j : Node o} {q m : ℕ} {e : V} {α : Node o → V}
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K I : Type*} [Field K] [DecidableEq I] [Fintype I] {s : Signs K I}
    {a : I → K}

noncomputable def Signs.offDiagonal (s : Signs K I) : (I → K) ≃ₗ[K] s.block.range :=
  LinearEquiv.ofInjective s.block s.block_injective

noncomputable def Signs.padded (s : Signs K I) : s.skews ≃ₗ[K] s.skews.map pad :=
  s.skews.equivMapOfInjective pad pad_injective

variable [CharZero K] [IsAlgClosed K] [Fintype ι]
    {r : Chevalley K (A.base o) s.algebra} (d : 3 ≤ Fintype.card I)

theorem split_layers_vector (c : Coordinates A o α e 1) (h : Standard r a 1) (l : Row A o 2) :
    (∀ i : Node o, A.bond i.val o ≠ 0 → 2 * ⟪e,α i⟫ / 2 = ‖e‖^2) ∧
    Nonempty (Layers (s.vector d) ((matrices r).map embed) (s.block a)) := by
  have t := h.line c (m := 2) rfl l
  rw [Nat.cast_one] at t
  refine ⟨fun i b => ?_,vector_layers d _ (c.model_independent rfl l) t l⟩
  simpa only [Nat.cast_one,Nat.cast_ofNat,one_smul] using c.length rfl l b

theorem split_layers_symmetric (c : Coordinates A o α e 2) (h : Standard r a 2) (l : Row A o 1) :
    (∀ i : Node o, A.bond i.val o ≠ 0 → 2 * ⟪(2:ℝ) • e,α i⟫ = ‖(2:ℝ) • e‖^2) ∧
    Nonempty (Layers (s.symmetric d) (matrices r) (s.tensor a a)) := by
  have t := h.line c (m := 1) rfl l
  rw [Nat.cast_ofNat] at t
  refine ⟨fun i b => ?_,symmetric_layers d _ (c.model_independent rfl l) t l⟩
  simpa only [Nat.cast_one,Nat.cast_ofNat,div_one] using c.length rfl l b

end QINilpotent.PaperII.OrthogonalModel
