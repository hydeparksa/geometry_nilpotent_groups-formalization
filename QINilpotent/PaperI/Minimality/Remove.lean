module

public import QINilpotent.PaperI.Minimality.Ideal

/-! The additional gauge removes the chosen row without requiring a choice of constant in the primitive. -/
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
variable [IsTopologicalGroup H] {m : ℕ} (D : CentralFiltration d m)
variable [IsProbabilityMeasure μ]
namespace Cocycle
variable {F : Cocycle μ G d}
variable {x y : Ω → M} {α β : L →ₗ[ℝ] Values M (Hilbert μ)}
    {N J : Submodule ℝ M}
variable {u : Hilbert μ} (l : Dual ℝ M) (hu : PolyMoments μ u)
    (hd : ∀ a, S.HasD e a u (fluct (α a) l)) (hm : ∀ a, PolyMoments μ (rep (α a)))
variable (hN : d.ideal N) (kill : ∀ a : M, ∀ b ∈ N, l (d.ad a b) = 0)
    {n : M} (hn : n ∈ N) (hl : l n = -1)
variable (r : F.Acts S) (strong : S.Strong) (s : F.Twisted e x α) (hα : Concentrated N α)
include D hu hd hm hN kill hn hl r strong s hα

theorem Twisted.remove_row (t : F.Twisted e (fun ω => d.product (x ω,u ω • n)) β) :
    Concentrated (N ⊓ LinearMap.ker l) β := by
  let z := fun ω => u ω • n
  have ez : z =ᵐ[μ] fun ω => d.relative (x ω) (d.product (x ω,z ω)) := by
    refine Eventually.of_forall fun ω => ?_
    apply d.exp.injective
    simp [d.exp_relative,ExpChart.product]
  have hz : ∀ᵐ ω ∂μ, z ω ∈ N := Eventually.of_forall fun ω => N.smul_mem _ hn
  have hp := lift_gauge l hu hd hm r.spatial strong n
  apply concentrated_of_const (fun a => mean μ (α a))
  intro a
  have he := s.intrinsic D hN t hα hp.poly.all ez hz
    (lift_rate l hu hd hm r.spatial strong n a)
  filter_upwards [hα a,s.difference D hN t ez hz a,hz,he] with ω ha hb hw hh
  refine ⟨?_,LinearMap.mem_ker.mpr ?_⟩
  · have hmem := N.add_mem hb ha
    rw [sub_add_sub_cancel] at hmem
    exact hmem
  · have eq := kills_derived l kill _ hh
    rw [map_sub,map_add,kill _ _ hw,add_zero,map_smul,hl,smul_eq_mul] at eq
    simp only [map_sub] at eq ⊢
    linarith

end Cocycle

end QINilpotent.PaperI.Scaling
