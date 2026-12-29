module

public import QINilpotent.PaperI.Attainment.Produce

/-! Linear tests for constancy modulo a subspace. -/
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
variable {x y : Ω → M} {α β : L →ₗ[ℝ] Values M (Hilbert μ)}
    {N J : Submodule ℝ M}

omit [IsTopologicalGroup G] [IsTopologicalGroup H] [FiniteDimensional ℝ L]
    [TopologicalSpace G] in
theorem mean_mem {p : Values M (Hilbert μ)} (hx : Realises p x) (h : ∀ᵐ ω ∂μ, x ω ∈ N) :
    mean μ p ∈ N := by
  apply (Submodule.Quotient.mk_eq_zero N).mp
  change N.mkQ (mean μ p) = 0
  have he : push N.mkQ p = 0 := by
    have hh := hx.push N.mkQ
    have hz := hh.sub hh
    rw [sub_self] at hz
    refine hh.eq (hz.congr ?_)
    filter_upwards [h] with ω hw
    rw [sub_self,show N.mkQ (x ω) = 0 from (Submodule.Quotient.mk_eq_zero N).mpr hw]
  rw [← mean_push,he,map_zero]

omit [IsTopologicalGroup G] [IsTopologicalGroup H] [FiniteDimensional ℝ L]
    [TopologicalSpace G] in
theorem Concentrated.transfer (s : Concentrated N α)
    (h : ∀ a, ∀ᵐ ω ∂μ, rep (β a) ω - rep (α a) ω ∈ N) : Concentrated N β := by
  intro a
  have hm := mean_mem ((rep_real _).sub (rep_real _)) (h a)
  rw [map_sub] at hm
  filter_upwards [s a,h a] with ω hs hh
  convert N.add_mem hs (N.sub_mem hh hm) using 1
  abel

omit [IsTopologicalGroup G] [IsTopologicalGroup H] [FiniteDimensional ℝ L]
    [TopologicalSpace G] in
theorem Concentrated.inf (s : Concentrated N α) (t : Concentrated J α) :
    Concentrated (N ⊓ J) α :=
  fun a => ((s a).and (t a)).mono fun _ h => h

omit [IsTopologicalGroup G] [IsTopologicalGroup H] [FiniteDimensional ℝ L]
    [TopologicalSpace G] in
theorem Concentrated.mono (s : Concentrated N α) (h : N ≤ J) : Concentrated J α :=
  fun a => (s a).mono fun _ hw => h hw

include D in
omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] [TopologicalSpace G] in
theorem concentrated_iff :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ I : LieIdeal ℝ M, Concentrated I.toSubmodule α ↔ Attains I α := by
  intro _ _ I
  unfold Concentrated Attains Within
  apply forall_congr'
  intro a
  have h := (rep_real _).unique (fluct_real (α a))
  exact eventually_congr (h.mono fun ω hw => by rw [hw]; rfl)

end Cocycle

end QINilpotent.PaperI.Scaling
