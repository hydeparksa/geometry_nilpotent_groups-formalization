module

public import QINilpotent.PaperI.GaugeConstant.Theorem

/-! A constant commutator preserves ordinary centring and gives another realisation of the same ideal. -/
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
variable [IsTopologicalGroup G] [FiniteDimensional ℝ L] {c : ℕ} (C : CentralFiltration e c)
    (Q : Split D) (h : F.Marked e S θ)

include Q in
omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] [IsProbabilityMeasure μ] in
theorem commutator_log {g : H} (hg : g ∈ commutator H) : Q.project 0 (d.exp.symm g) = 0 := by
  let f : H →* Multiplicative (Q.Layer 0) := {
    toFun := fun g => Multiplicative.ofAdd (Q.project 0 (d.exp.symm g))
    map_one' := by simp [← d.zero]
    map_mul' := by
      intro g h
      exact congrArg Multiplicative.ofAdd (by
        simpa only [ExpChart.product,d.exp.apply_symm_apply] using!
          abelian_product D (Q.project 0) Q.ordinary.kill (d.exp.symm g) (d.exp.symm h)) }
  exact congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp
    (Group.Abelianization.commutator_le_ker f hg))

variable {Z : Change e S d} (k : F.Marked e S Z.θ) (hz : Realising N Z)
include C Q k hz

theorem Realising.translate (hN : d.ideal N) {g : H} (hg : g ∈ commutator H) :
    ∃ Y : Change e S d, Y.θ = Z.θ ∧ Y.ψ = conjugate d g Z.ψ ∧
      Realises Y.b (post d g (rep Z.b)) ∧ Realising N Y := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  have hx := gauge_post D (hz.gauge k) g
  obtain ⟨Y,hθ,hψ,hb,hm⟩ := k.recover D C Q hx ((hz.twisted D k).post g)
  refine ⟨Y,hθ,hψ,hb,hx.poly.congr (hb.unique (rep_real _)),hm,?_,?_⟩
  · rw [hψ]; exact hz.attained.conjugate D hN g
  let f := Q.project 0
  have ep : push f Y.b = push f (Z.b + simple (d.exp.symm g) (ones μ)) := by
    apply (hb.push f).eq
    apply (((rep_real _).add (const_real _)).push f).congr
    exact Eventually.of_forall fun _ => (map_add f _ _).trans
      (abelian_product D f Q.ordinary.kill _ _).symm
  have he := congrArg (mean μ) ep
  rw [mean_push,mean_push,map_add,mean_const,map_add,
    hz.centre f Q.ordinary.kill,commutator_log D Q hg,add_zero] at he
  rw [derived_top D,← Q.first_ker]
  exact he

end Cocycle

end QINilpotent.PaperI.Scaling
