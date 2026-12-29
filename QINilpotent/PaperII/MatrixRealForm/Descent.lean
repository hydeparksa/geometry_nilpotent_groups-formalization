module

public import QINilpotent.PaperII.MatrixRealForm.Vector
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Real descent after split:layers. Only the complex simple matrices, real infinitesimal action and real tangent relations enter the two comparison theorems. -/
@[expose] public section
namespace QINilpotent.PaperII.OrthogonalModel
open Module Set LieAlgebra
open Matrix RealLayers

variable {I : Type*} [DecidableEq I] [Fintype I] {s : Signs ℝ I}
    {X Y : Matrix I I ℝ} {U V : Matrix I I ℂ} {a : I → ℝ} {b : I → ℂ}
attribute [local instance 100] LieRing.ofAssociativeRing
open Serre PeriodicModel
variable {M ι E : Type*} [LieRing M] [LieAlgebra ℝ M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι]
    {A : Datum ι} {o : ι} {t : I} {d : 3 ≤ Fintype.card I}
    {r : Chevalley ℂ (A.base o) (Matrix I I ℂ)}

theorem compare_vector (h : Lorentz s t) (R : Realisation E A o) (u : R.Independent)
    (b : Line s.complex r (fun i => (a i : ℂ)) 1) (l : Row A o 2)
    {θ : (s.vector d).P →ₗ[ℝ] M} (g : LieSubalgebra.lieSpan ℝ M (range θ) = ⊤)
    (c : Compatible θ) (q : Kills θ ⟨s.block a,⟨a,rfl⟩⟩ 2) : Comparison θ := by
  obtain ⟨e⟩ := vector_layers d R u b l
  have p := b.block_highest d
  rw [← s.include_block] at e p
  exact (s.vectorForm d).compare _ g c (h.vector d) q l p e

theorem compare_symmetric (h : Lorentz s t) (R : Realisation E A o) (u : R.Independent)
    (b : Line s.complex r (fun i => (a i : ℂ)) 2) (l : Row A o 1)
    {θ : (s.symmetric d).P →ₗ[ℝ] M} (g : LieSubalgebra.lieSpan ℝ M (range θ) = ⊤)
    (c : Compatible θ) {v : s.tensor a a ∈ s.traceless}
    (q : Kills θ ⟨s.tensor a a,v⟩ 1) : Comparison θ := by
  obtain ⟨e⟩ := symmetric_layers d R u b l
  have p := b.square_highest d
  rw [← s.include_tensor] at e p
  exact (s.symmetricForm d).compare _ g c (h.symmetric d) q l p e

end QINilpotent.PaperII.OrthogonalModel
