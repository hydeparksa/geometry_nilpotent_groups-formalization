module

public import QINilpotent.PaperI.GaugeConstant.Bracket

/-! Exponentiating the derived Lie algebra lands in the group commutator subgroup. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Geometry

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} (D : CentralFiltration d m)
    {A : Type*} [CommGroup A] (f : H →* A)
namespace Abelian
include D

include f in
theorem kill (x : M) (hx : x ∈ series D 1) : f (d.exp x) = 1 := by
  suffices ∀ k i : ℕ, m ≤ i+1+k → ∀ y ∈ series D (i+1), f (d.exp y) = 1 from
    this m 0 (by omega) x hx
  intro k
  induction k with
  | zero =>
    intro i hi y hy
    have hz := (intrinsic D).nested (show m ≤ i+1 by omega) hy
    rw [(intrinsic D).stop,Submodule.mem_bot] at hz
    rw [hz,d.zero,map_one]
  | succ k ih =>
    intro i hi
    exact step D f (ih (i+1) (by omega))

theorem mem {N : Submodule ℝ M} {x : M} (h : x ∈ derived d N) :
    d.exp x ∈ commutator H := by
  have hh : derived d N ≤ derived d ⊤ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,_,z,_,rfl⟩
    exact Submodule.subset_span ⟨_,Submodule.mem_top,_,Submodule.mem_top,rfl⟩
  rw [← Group.Abelianization.ker_of,MonoidHom.mem_ker]
  exact kill D _ x (by rw [← Cocycle.derived_top D]; exact hh h)

end Abelian

end QINilpotent.PaperI.Scaling
