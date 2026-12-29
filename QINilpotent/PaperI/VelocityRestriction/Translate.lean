module

public import QINilpotent.PaperI.GaugeVelocity.Local

/-! The derivative along a translated line in the full logarithmic coordinates. -/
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
variable [IsTopologicalGroup H] {m : ℕ} {D : CentralFiltration d m} (Q : Split D)
variable [IsProbabilityMeasure μ]
namespace Cocycle
variable {F : Cocycle μ G d} (v : F.Velocity e θ)

include Q v

theorem Velocity.translated (a : L) (g : G) :
    Rate μ (fun t => F.b (g * e.exp (t • a))) (F.b g)
      (fun ω => d.psi (F.b g ω) (rep (θ a) (F.shift g ω))) := by
  let y (ω : Ω) := rep (θ a) (F.shift g ω)
  have hd (ω : Ω) : HasDerivAt
      (fun t : ℝ => d.product ((F.b g ω,(0:M)) + t • ((0:M),y ω)))
      (d.psi (F.b g ω) (y ω)) 0 := by
    have hh : HasDerivAt (fun t : ℝ => t • y ω) (y ω) 0 :=
      by simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const (y ω)
    have h := ExpChart.left_at_zero D.smooth (F.b g ω)
    have h0 : (0:ℝ) • y ω = 0 := zero_smul _ _
    rw [← h0] at h
    simpa only [Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero,zero_add,Function.comp_def]
      using h.comp_hasDerivAt 0 hh
  have hh := ((Rate.fixed (F.moments g)).pair ((v a).shift (F.mp g))).chain
    (product_poly Q) (Eventually.of_forall hd)
  apply hh.congr (fun t => (F.rule g _).symm) _ (ae_eq_refl _)
  exact Eventually.of_forall fun _ => by simp [ExpChart.product,d.zero]

theorem Velocity.along (a : L) (s : ℝ) :
    Rate μ (fun t => F.b (e.exp ((s+t) • a))) (F.b (e.exp (s • a)))
      (fun ω => d.psi (F.b (e.exp (s • a)) ω) (rep (θ a) (F.shift (e.exp (s • a)) ω))) := by
  simpa only [e.line] using v.translated Q a (e.exp (s • a))

end Cocycle

end QINilpotent.PaperI.Scaling
