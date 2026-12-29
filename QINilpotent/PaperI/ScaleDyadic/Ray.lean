module

public import QINilpotent.PaperI.ScaleDyadic.Scale

/-! Doubling along one exponential ray in the logarithmic cocycle. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {Ω G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ExpChart H M}

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace G] [IsTopologicalGroup G] {e : ExpChart G L}
    {m : ℕ} {D : CentralFiltration d m}
    [FiniteDimensional ℝ M] [IsProbabilityMeasure μ]

namespace Cocycle
variable (F : Cocycle μ G d) (Q : Split D)
variable (e : ExpChart G L)

noncomputable def atRay (n : ℕ) (x : L) := e.exp (radius n • x)

noncomputable def ray (n : ℕ) (x : L) (ω : Ω) := Q.dil (dy n) (F.b (atRay e n x) ω)

omit [IsProbabilityMeasure μ] [IsTopologicalGroup G] in
theorem ray_mem (n : ℕ) (x : L) : HasMoments μ (F.ray Q e n x) :=
  (F.moments _).linear (Q.dil _)

omit [IsProbabilityMeasure μ] [IsTopologicalGroup G] in
theorem ray_bounded (h : F.LocallyBounded) (n i : ℕ) (x : L)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p ≠ ∞) :
    ∃ B, ∀ᶠ y in 𝓝 x, lpNorm (fun ω => Q.pr i (F.ray Q e n y ω)) p μ ≤ B := by
  let A := ((Q.pr i).comp (Q.dil (dy n))).toContinuousLinearMap
  have hc : Continuous (atRay e n) :=
    e.exp.continuous.comp (continuous_const.smul continuous_id)
  obtain ⟨B,hB⟩ := F.local_image h A (atRay e n x) hp ht
  exact ⟨B,(hc.tendsto x).eventually hB⟩

omit [IsProbabilityMeasure μ] [IsTopologicalGroup G] in
theorem ray_double (n : ℕ) (x : L) :
    F.ray Q e (n+1) x =ᵐ[μ] fun ω =>
      Q.dil (1/2) (Q.prod (dy n) (F.ray Q e n x ω)
        (F.ray Q e n x (F.shift (atRay e n x) ω))) := by
  have h : atRay e (n+1) x = atRay e n x * atRay e n x := by rw [atRay,radius_step,e.line]; rfl
  filter_upwards [F.rule (atRay e n x) (atRay e n x)] with ω hw
  simp only [ray,h,hw,dy_step,Q.prod_scale (dy_pos _).ne',Q.dil_dil]

end Cocycle

end QINilpotent.PaperI.Scaling
