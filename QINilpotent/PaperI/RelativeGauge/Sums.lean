module

public import QINilpotent.PaperI.RelativeGauge.Raise

/-! Infinitesimal comparison modulo an ideal and a term of the central filtration. -/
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

theorem between_mod (hu : u-s ∈ N) (hx : x-y ∈ N ⊔ D.stage i) (hv : v-t ∈ N) :
    (d.ad x u + d.psi x (v-u)) - (d.ad y s + d.psi y (t-s)) ∈ N ⊔ D.stage (i+1) := by
  have hh := (between_deriv D.smooth x u v).fun_sub (between_deriv D.smooth y s t)
  apply (N ⊔ D.stage (i+1)).isClosed_of_finiteDimensional.mem_of_tendsto
    (hasDerivAt_iff_tendsto_slope_zero.mp hh)
  apply Eventually.of_forall
  intro r
  apply Submodule.smul_mem
  simp only [zero_add,zero_smul,add_zero,Prod.smul_mk,Prod.mk_add_mk,smul_zero]
  have zero (a : M) : changeLog d (0,a,0) = a := by simp [changeLog,ExpChart.product,d.zero]
  rw [zero,zero]
  have left : r • u - r • s ∈ N := by rw [← smul_sub]; exact N.smul_mem _ hu
  have right : r • v - r • t ∈ N := by rw [← smul_sub]; exact N.smul_mem _ hv
  convert translate_mod D hN left hx right using 1
  abel

omit D [FiniteDimensional ℝ M] in
theorem ideal_sup (hJ : d.ideal J) : d.ideal (N ⊔ J) := by
  intro a b hb
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hb
  rw [map_add]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (hN _ hx)) (Submodule.mem_sup_right (hJ _ hy))

omit D [FiniteDimensional ℝ M] in
theorem ideal_inf (hJ : d.ideal J) : d.ideal (N ⊓ J) :=
  fun a _ h => ⟨hN a h.1,hJ a h.2⟩

end Cocycle

end QINilpotent.PaperI.Scaling
