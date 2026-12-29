module

public import QINilpotent.PaperII.RealExtension.Row

/-! The comparison now asks only for the real first-layer map, its infinitesimal action and the indicated real relation. The simple matrices are used in the complex model alone. -/
@[expose] public section
namespace QINilpotent.PaperII.RealLayers
open Module Set LieAlgebra
open Serre PeriodicModel
open scoped TensorProduct

variable {L M : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing M] [LieAlgebra ℝ M]
    {D : Pair ℝ L} {P : Submodule ℝ L} {θ : D.P →ₗ[ℝ] M}
    {x y a b : L} {u v : M} {n m : ℕ}
variable {N : Type*} [LieRing N] [LieAlgebra ℂ N] [LieAlgebra ℝ N] [IsScalarTower ℝ ℂ N]
    {C : Pair ℂ N} {i : L →ₗ⁅ℝ⁆ N}

variable {ι : Type*} [DecidableEq ι] {A : Datum ι} {o : ι}
    [FiniteDimensional ℂ N] {r : Chevalley ℂ (A.base o) N}

theorem RealForm.compare (f : RealForm D C i) (p : D.P)
    (g : LieSubalgebra.lieSpan ℝ M (range θ) = ⊤)
    (c : Compatible θ) (s : OrthogonalModel.SimpleEven D)
    (b : Kills θ p m) (l : OrthogonalModel.Row A o m)
    (h : PeriodicModel.Highest C r (i p.val)) (e : Layers C r (i p.val)) :
    Comparison θ := by
  choose F a using fun j => f.complex_action c (h.letter j)
  have t : Target h (f.extendMap θ) F := by
    refine ⟨f.generated g,a,?_⟩
    intro j q
    rw [l j q,← (a j).on_first]
    exact f.row b _ (a j).mem
  exact t.comparison e (i := i) realIn_injective (fun x => f.odd _ x.property)
    (f.extend_original θ) c s

end QINilpotent.PaperII.RealLayers
