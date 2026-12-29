module

public import QINilpotent.PaperI.TransportFixed.Derivative
public import QINilpotent.PaperI.TransportFixed.Moments
public import QINilpotent.PaperI.MarkMC.Centred

/-! Conditional weak curl. The inner derivative vanishes against fixed tests, and centring removes exactly the constant bracket. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)} {J : Subgroup G} [J.Normal]
    {x y dx dy : Hilbert μ} {X Y : L} (P : Spatial S) (strong : S.Strong) (law : smoothLaw e)
variable {H : Type*} [LieRing H] [LieAlgebra ℝ H] [FiniteDimensional ℝ H]
    {ψ : L →ₗ[ℝ] Values H (Hilbert μ)}
    (hs : Stationary S) (mc : MC e S ψ)

omit [IsProbabilityMeasure μ] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem off_q_adj (J : Subgroup G) [J.Normal] (x u : Hilbert μ) :
    ⟪off S (Q S J x),u⟫ = ⟪x,Q S J (off S u)⟫ :=
  ((Space.fixed S ⊤).perp.symm _ _).trans ((Space.fixed S J).symm _ _)

include P strong law hs mc in
theorem weak_curl (mem : ∀ t : ℝ, e.exp (t • Y) ∈ J) (f : Dual ℝ H)
    (hy : Good (fluct (ψ Y) f)) {z : Hilbert μ} (hz : Good z)
    (target : ∀ r : Values H (Hilbert μ),
      Realises r (fun ω => ⁅rep (fluct (ψ X)) ω,rep (fluct (ψ Y)) ω⁆) →
      off S (Q S J (twistDefect (e := e) (avg ψ) (fluct.comp ψ) X Y f - r f)) = z) :
    S.HasD e X (off S (Q S J (fluct (ψ Y) f))) z := by
  apply strong_derivative P strong law ((hy.q P J).centred P).all hz.all
  intro u hu
  obtain ⟨r,hr,d⟩ := mc.centred hs law X Y
  have hc : S.Smooth e (off S u) := Action.smooth_proj hu _
  have hb : S.Smooth e (Q S J (off S u)) := Action.smooth_proj hc _
  have h := d f _ hb
  have kill := q_kill mem (hc.hasD law Y)
  rw [Action.d_proj law hc,Action.d_proj law hc] at h
  change _ - _ = ⟪_,Q S J (off S u)⟫ at h
  rw [show (Space.fixed S J).P (S.D e Y (off S u)) = 0 from kill,inner_zero_right,
    zero_sub,Action.d_proj law hu (Space.fixed S ⊤).perp] at h
  rw [← target _ hr,map_sub,map_sub]
  rw [← off_fluct hs r f]
  rw [← map_sub,← map_sub,off_q_adj,off_q_adj]
  exact h.symm

end QINilpotent.PaperI.Transport
