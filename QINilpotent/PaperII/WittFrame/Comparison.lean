module

public import QINilpotent.PaperII.WittFrame.Lorentz

/-! The two real comparison theorems with all simple-root data discharged. They use just the real generating map, its infinitesimal action and the indicated real relation. -/
@[expose] public section
namespace QINilpotent.PaperII.Witt
open Module Set LieAlgebra
open Matrix Serre OrthogonalModel
open scoped RealInnerProductSpace

variable {I : Type*} [DecidableEq I] [Fintype I] {s : Signs ℝ I}
    {X Y : Matrix I I ℝ} {U V : Matrix I I ℂ} {a : I → ℝ} {b : I → ℂ}
attribute [local instance 100] LieRing.ofAssociativeRing
variable {i j t : I} {d : 3 ≤ Fintype.card I} {M : Type*} [LieRing M] [LieAlgebra ℝ M]
open RealLayers

theorem vector (h : Lorentz s t) (n : i ≠ t)
    {θ : (s.vector d).P →ₗ[ℝ] M} (g : LieSubalgebra.lieSpan ℝ M (range θ) = ⊤)
    (c : Compatible θ) (q : Kills θ ⟨s.block (ray t i 1),⟨_,rfl⟩⟩ 2) : Comparison θ := by
  obtain ⟨J,u,v,p,⟨f⟩,⟨w⟩⟩ := full_system h n d
  have b := f.line (q := 1) (m := 2) rfl
  rw [Nat.cast_one] at b
  have r := p.final_row (q := 1) (m := 2) rfl
  have x := w.coordinates (q := 1) (m := 2) rfl
  exact compare_vector h _ (x.model_independent rfl r) b r g c q

theorem square_mem (h : Lorentz s t) (n : i ≠ t) :
    s.tensor (ray t i 1) (ray t i 1) ∈ s.traceless :=
  s.mem_traceless.mpr ⟨s.reflect_tensor _ _,(s.trace_tensor _ _).trans (h.null n (one_mul 1))⟩

theorem symmetric (h : Lorentz s t) (n : i ≠ t)
    {θ : (s.symmetric d).P →ₗ[ℝ] M} (g : LieSubalgebra.lieSpan ℝ M (range θ) = ⊤)
    (c : Compatible θ) (q : Kills θ ⟨_,square_mem h n⟩ 1) : Comparison θ := by
  obtain ⟨J,u,v,p,⟨f⟩,⟨w⟩⟩ := full_system h n d
  have b := f.line (q := 2) (m := 1) rfl
  rw [Nat.cast_ofNat] at b
  have r := p.final_row (q := 2) (m := 1) rfl
  have x := w.coordinates (q := 2) (m := 1) rfl
  exact compare_symmetric h _ (x.model_independent rfl r) b r g c q

end QINilpotent.PaperII.Witt
