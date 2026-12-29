module

public import QINilpotent.PaperI.CycleParts.Form

/-! Paper I §17, eq:cycleibp and its diagonal specialisation. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {S : Action G (Hilbert μ)}
variable {ι : Type*} {I : Finset ι} {a : ι → L} {b : ι → Fourth μ}
    {Y : L} {α : L →ₗ[ℝ] Fourth μ}
    {R : FourthAction S} {h u : Fourth μ} {dh du : L →ₗ[ℝ] Fourth μ}
variable [FiniteDimensional ℝ L] (hS : S.Strong) (law : smoothLaw e)
    (he : Divergence I a b Y α S e) (hu : R.Graph e u du)
    {x : Hilbert μ} {d : L →ₗ[ℝ] Hilbert μ} (hx : S.Graph e x d)

include hu hx in
omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem square_ibp (v : L) :
    ⟪times u (du v),x⟫ = -(1/2 : ℝ) * ⟪times u u,d v⟫ := by
  have hh := ((hu v).prod (hu v)).skew (hx v)
  rw [times_comm (du v),inner_add_left] at hh
  linarith

include hS law he hu

include hx in
theorem cycleibp :
    ⟪form I a b α,x⟫ = ⟪form I a b (α-du),x⟫ - ∑ i ∈ I, ⟪times u (b i),d (a i)⟫ +
      ⟪times u ((α-du) Y),x⟫ - (1/2 : ℝ) * ⟪times u u,d Y⟫ := by
  have hh := extend_four hS law R I (fun i => times u (b i)) a
    (times u (α Y) - form I a b du) (fun _ _ hg => he.product I a b Y α hu hg) hx
  rw [form_sub,inner_sub_left,LinearMap.sub_apply,map_sub,inner_sub_left,hh,
    inner_sub_left,square_ibp hu hx Y]
  ring

theorem cycle_diag :
    2 * ⟪form I a b α,embed u⟫ =
      2 * ⟪form I a b (α-du),embed u⟫ + ⟪times u ((α-du) Y),embed u⟫ := by
  have hg : S.Graph e (embed u) (embed.toLinearMap.comp du) := fun v => (hu v).lift
  have hh := cycleibp hS law he hu hg
  have hw : ∑ i ∈ I, ⟪times u (b i),embed (du (a i))⟫ = ⟪form I a b du,embed u⟫ := by
    rw [form,sum_inner]
    exact Finset.sum_congr rfl fun i _ => by rw [times_swap,real_inner_comm,times_comm (b i)]
  simp only [LinearMap.comp_apply,ContinuousLinearMap.coe_coe,hw,form_sub,inner_sub_left,
    (hu Y).cube] at hh
  rw [form_sub,inner_sub_left]
  linarith

end QINilpotent.PaperI.Mark
