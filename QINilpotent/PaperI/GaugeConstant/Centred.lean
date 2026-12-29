module

public import QINilpotent.PaperI.GaugeConstant.Commutator

/-! Ordinary centring puts the normalising constant in the group commutator subgroup. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Geometry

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
variable {Z Y : Change e S d} (hZ : Realising N Z) (hY : Realising J Y)
    {z : Ω → M} {p : Values M (Hilbert μ)} {g : H}
include D hZ hY

theorem Realising.constant_mem
    (ez : z =ᵐ[μ] fun ω => d.relative (rep Z.b ω) (post d g (rep Y.b) ω))
    (hp : Realises p z) (hc : mean μ p ∈ derived d J) : g ∈ commutator H := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  obtain ⟨Q⟩ := split_exists D
  let f := Q.project 0
  have kill : ∀ x y, f (d.ad x y) = 0 := Q.ordinary.kill
  have hd : derived d J ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,_,y,_,rfl⟩
    exact kill _ _
  have ep : push f p = push f (Y.b + simple (d.exp.symm g) (ones μ) - Z.b) := by
    apply (hp.push f).eq
    apply ((((rep_real _).add (const_real _)).sub (rep_real _)).push f).congr
    filter_upwards [ez] with ω hw
    have hu : z ω = d.product (-rep Z.b ω,d.product (rep Y.b ω,d.exp.symm g)) := by
      apply d.exp.injective
      simp only [hw,d.exp_relative,post_exp,ExpChart.product,d.exp.apply_symm_apply,d.neg]
    rw [hu,abelian_product D f kill,abelian_product D f kill,map_neg,map_sub,map_add]
    abel
  have he := congrArg (mean μ) ep
  rw [mean_push,mean_push,map_sub,map_add,mean_const,map_sub,map_add,
    hZ.centre f kill,hY.centre f kill,LinearMap.mem_ker.mp (hd hc),zero_add,sub_zero] at he
  rw [← d.exp.apply_symm_apply g]
  apply Abelian.mem D (N := ⊤)
  rw [derived_top D,← Q.first_ker]
  exact he.symm

end Cocycle

end QINilpotent.PaperI.Scaling
