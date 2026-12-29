module

public import QINilpotent.PaperI.OrderedDiagonal.Basis

/-! A regular row comes from one bracket against the definite direction.
This gives the rowwise estimate without taking a maximum over indices. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Module Filter Topology


namespace Kernels
open Ordered

variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] (A : Diagonal T ι)

theorem diagonal_row {l : Dual ℝ U} (hl : l ∈ T.first.dualAnnihilator) :
    ∃ x : U, (T.T.flip x).flip A.d = l := by
  let x : U := ∑ i, l (A.e i) • A.e i
  have coord (j : ι) : A.x j x = l (A.e j) := by
    simp [x,map_sum,A.xe,mul_ite]
  refine ⟨x,?_⟩
  apply LinearMap.ext
  intro v
  have rem : v - ∑ i, A.x i v • A.e i ∈ T.first := by
    apply (A.first _).mpr
    intro j
    simp [map_sum,A.xe,mul_ite]
  have zero := (Submodule.mem_dualAnnihilator _).mp hl _ rem
  change T.T v x A.d = l v
  rw [A.definite]
  symm
  simpa only [map_sub,map_sum,map_smul,smul_eq_mul,sub_eq_zero,coord] using zero

end Kernels

end QINilpotent.PaperI
