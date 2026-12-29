module

public import QINilpotent.PaperI.InnerIdeal.Marking
public import QINilpotent.Common.ProductError

/-! Exponentiation of the inner ideal and of the inverse images of subspaces. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {H : Type*} [LieRing H] [LieAlgebra ℝ H] {N : LieIdeal ℝ H}
    {A : L →ₗ[ℝ] H} {U : Type*} [AddCommGroup U] [Module ℝ U]

namespace FirstMap
variable (h : FirstMap e A N) (V : Piece N (second N) U)
variable {c : ℕ} (C : CentralFiltration e c) [FiniteDimensional ℝ L]

noncomputable def D : Subgroup G := C.subgroup h.ideal.closedUnder

theorem mem_D (g : G) : g ∈ h.D C ↔ e.exp.symm g ∈ inner A N := Iff.rfl

theorem exp_mem (x : L) : e.exp x ∈ h.D C ↔ x ∈ inner A N :=
  C.exp_mem h.ideal.closedUnder x

instance normal : (h.D C).Normal := C.normal h.ideal

theorem closed : IsClosed (h.D C : Set G) := C.closed h.ideal.closedUnder

noncomputable def DOver (B : Submodule ℝ U) : Subgroup G := C.subgroup (h.over_closed V B)

theorem mem_over (B : Submodule ℝ U) (g : G) :
    g ∈ h.DOver V C B ↔ g ∈ h.D C ∧ V.p (A (e.exp.symm g)) ∈ B := Iff.rfl

theorem mono : Monotone (h.DOver V C) := by
  intro B B' hB g hg
  exact ⟨hg.1,hB hg.2⟩

theorem top : h.DOver V C ⊤ = h.D C := by
  ext g
  simp only [mem_over,Submodule.mem_top,and_true]

theorem mul {g k : G} (hg : g ∈ h.D C) (hk : k ∈ h.D C) :
    V.p (A (e.exp.symm (g*k))) = V.p (A (e.exp.symm g)) + V.p (A (e.exp.symm k)) := by
  have he := C.product_mod (M := LinearMap.ker (V.p.comp A)) h.ideal.closedUnder
    (fun _ hx _ hy => h.kill V hx hy) ((h.mem_D C g).mp hg) ((h.mem_D C k).mp hk)
  rw [LinearMap.mem_ker,LinearMap.comp_apply,ExpChart.product,e.exp.apply_symm_apply,
    e.exp.apply_symm_apply,map_sub,map_add,map_sub,map_add,sub_eq_zero] at he
  exact he

noncomputable def additive : h.D C →* Multiplicative U where
  toFun g := Multiplicative.ofAdd (V.p (A (e.exp.symm g.val)))
  map_one' := by simp [e.exp.symm_apply_eq.mpr e.zero.symm]
  map_mul' g k := congrArg Multiplicative.ofAdd (h.mul V C g.property k.property)

end FirstMap

end QINilpotent.PaperI.Mark
