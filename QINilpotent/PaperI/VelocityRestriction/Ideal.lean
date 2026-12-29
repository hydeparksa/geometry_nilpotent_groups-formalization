module

public import QINilpotent.PaperI.VelocityRestriction.Translate

/-! Left translation preserves tangency to a Lie ideal in logarithmic coordinates. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
variable [IsTopologicalGroup H] {m : ℕ}
variable [IsProbabilityMeasure μ]
namespace Cocycle
variable {F : Cocycle μ G d} (v : F.Velocity e θ)
variable (D : CentralFiltration d m) {N : Submodule ℝ M} (hN : d.ideal N)
    {a : L} (h : ∀ᵐ ω ∂μ, rep (θ a) ω ∈ N)

include D hN

theorem psi_mem (x : M) {y : M} (hy : y ∈ N) : d.psi x y ∈ N := by
  have hh : HasDerivAt (fun t : ℝ => t • y) y 0 :=
    by simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const y
  have hd := ExpChart.left_at_zero D.smooth x
  have h0 : (0:ℝ) • y = 0 := zero_smul _ _
  rw [← h0] at hd
  have h' := hasDerivAt_iff_tendsto_slope_zero.mp (hd.comp_hasDerivAt 0 hh)
  apply N.isClosed_of_finiteDimensional.mem_of_tendsto h'
  apply Eventually.of_forall
  intro t
  apply N.smul_mem
  simp only [Function.comp_apply,zero_add,zero_smul]
  exact D.product_congr hN (by simp) (by rw [sub_zero]; exact N.smul_mem _ hy)

include v h

theorem Velocity.row_zero (l : Dual ℝ M) (hl : ∀ x ∈ N, l x = 0) :
    F.row l (e.exp a) = 0 := by
  obtain ⟨Q⟩ := split_exists D
  have hd (s : ℝ) : HasDerivAt (fun t : ℝ => F.row l (e.exp (t • a))) 0 s := by
    refine ((v.along Q a s).linear l).hilbert (fun _ => F.row_ae _ _) ?_
    apply (Lp.coeFn_zero ℝ 2 μ).trans
    filter_upwards [(F.mp (e.exp (s • a))).quasiMeasurePreserving.ae h] with ω hw
    exact (hl _ (psi_mem D hN _ hw)).symm
  simpa only [one_smul,zero_smul,e.zero,F.row_one,smul_zero,add_zero] using
    primitive_constant hd 1

end Cocycle

end QINilpotent.PaperI.Scaling
