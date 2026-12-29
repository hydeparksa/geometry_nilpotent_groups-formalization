module

public import QINilpotent.PaperI.InnerFixed.Adjoint

/-! An inner automorphism acts trivially on the common fixed space of the mean marking. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    {m : ℕ} (D : CentralFiltration d m)
namespace Cocycle
variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} (A : L →ₗ[ℝ] M)
    {U : Type*} [AddCommGroup U] [Module ℝ U]

theorem fixes_layer :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U),
      FirstMap e A I → ∀ g u, u ∈ fixedLayer A V → V.p (d.Ad g (V.s u)) = u := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I V b g u hu
  have ha (x : M) : d.ad x (V.s u) ∈ (second I).toSubmodule := by
    obtain ⟨a,ha⟩ := b.onto x
    have he := LinearMap.mem_ker.mp (iInf_le (fun z => LinearMap.ker (V.act A z)) a hu)
    rw [V.act_apply] at he
    have h₁ := (V.zero _ (I.lie_mem (V.mem u))).mp he
    have h₂ : ⁅x - A a,V.s u⁆ ∈ second I := by
      rw [← lie_skew]
      exact (second I).neg_mem ((second I).lie_mem ha)
    rw [sub_lie] at h₂
    have hk := (second I).add_mem h₂ h₁
    rw [sub_add_cancel] at hk
    exact hk
  have he := V.kill _ (Ad_fixed_mod D (N := (second I).toSubmodule)
    (fun _ _ hz => (second I).lie_mem hz) ha g)
  rwa [map_sub,V.inv,sub_eq_zero] at he

end Cocycle

end QINilpotent.PaperI.Scaling
