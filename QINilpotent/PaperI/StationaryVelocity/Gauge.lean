module

public import QINilpotent.PaperI.StationaryVelocity.First

/-! The stationary conclusions are preserved by unbounded changes of gauge. -/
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
variable [IsTopologicalGroup G] [FiniteDimensional ℝ L] {c : ℕ} (C : CentralFiltration e c)
namespace Cocycle
variable {F : Cocycle μ G d}
variable {Z : Change e S d} (Q : Split D) (h : F.Marked e S Z.θ)

include h Q

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem Marked.unchanged (a : L) : Q.pr 0 (mean μ (Z.ψ a)) = Q.pr 0 (mean μ (Z.θ a)) := by
  have kill (x y : M) : Q.pr 0 (d.ad x y) = 0 :=
    Q.kill (Nat.lt_succ_self 0) ((intrinsic D).lower x (p := 0) Submodule.mem_top)
  have he : push (Q.pr 0) (Z.ψ a) = push (Q.pr 0) (Z.θ a) + push (Q.pr 0) (Z.d a) := by
    apply Realises.eq ((rep_real _).push _)
    apply (((rep_real (Z.θ a)).push (Q.pr 0)).add ((rep_real _).push _)).congr
    filter_upwards [Z.gauged a] with ω hw
    rw [hw,gauge_one D.smooth _ kill]
  rw [← mean_push,he,map_add,mean_push,mean_push,h.stationary.D_zero (Z.log_deriv a),
    map_zero,add_zero]

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem Marked.change (hb : HasMoments μ (rep Z.b)) (hm : ∀ a, HasMoments μ (rep (Z.d a))) :
    (h.acts.change Q hb).Marked e S Z.ψ := by
  obtain ⟨r,v,bd⟩ := h.acts.transform Q Z h.velocity h.strong hb hm h.bounded
  refine ⟨v,r,h.strong,h.stationary,bd,h.dims,fun y => ?_⟩
  obtain ⟨x,hx⟩ := h.onto y
  refine ⟨x,?_⟩
  rw [derived_top D,Q.mem_iff] at hx ⊢
  intro i hi
  have e : i = 0 := by omega
  have hx' := hx 0 (by decide)
  rw [map_sub] at hx'
  rw [e,map_sub,h.unchanged D Q]
  exact hx'

end Cocycle

end QINilpotent.PaperI.Scaling
