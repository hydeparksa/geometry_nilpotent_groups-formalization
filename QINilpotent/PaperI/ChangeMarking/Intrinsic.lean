module

public import QINilpotent.PaperI.CentredGauge.Endpoint

/-! The differential of a change taking values in the attained ideal. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    {m : ℕ} (D : CentralFiltration d m)
namespace Cocycle
variable {N J : Submodule ℝ M} {x y u v s t : M} {i : ℕ} (hN : d.ideal N)

include D hN

theorem psi_derived {x y : M} (hx : x ∈ N) (hy : y ∈ N) :
    y - d.psi x y ∈ derived d N := by
  have hh := D.dexp_mod hN.closedUnder (M := derived d N)
    (fun _ a _ b => ad_derived d a b) hx (psi_mem D hN x hy)
  rwa [ExpChart.dexp_psi D.smooth] at hh

omit [FiniteDimensional ℝ M] in
theorem ideal_derived : d.ideal (derived d N) := by
  intro x y hy
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a,ha,b,hb,rfl⟩ := hz
    rw [ExpChart.ad_leibniz D.smooth]
    exact Submodule.add_mem _ (ad_derived d (hN x ha) hb) (ad_derived d ha (hN x hb))
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add v w _ _ hv hw => rw [map_add]; exact Submodule.add_mem _ hv hw
  | smul a v _ hv => rw [map_smul]; exact Submodule.smul_mem _ _ hv

theorem velocity_mod {x a b u : M} (hx : x ∈ N) (ha : a-u ∈ N) (hb : b-a ∈ N) :
    (b-a) - ((d.ad x a + d.psi x (b-a)) + d.ad u x) ∈ derived d N := by
  have he := ad_derived d hx ha
  rw [map_sub,ExpChart.ad_skew D.smooth x u] at he
  convert (derived d N).sub_mem (psi_derived D hN hx hb) he using 1
  abel

theorem Ad_ideal (g : H) {x : M} (hx : x ∈ N) : d.Ad g x ∈ N := by
  simpa only [one_smul,d.exp.apply_symm_apply] using D.Ad_stable (hN (d.exp.symm g)) hx 1

theorem Ad_ideal_iff (g : H) (x : M) : d.Ad g x ∈ N ↔ x ∈ N := by
  refine ⟨fun h => ?_,Ad_ideal D hN g⟩
  simpa only [← d.Ad_mul,inv_mul_cancel,d.Ad_one] using Ad_ideal D hN g⁻¹ h

end Cocycle

end QINilpotent.PaperI.Scaling
