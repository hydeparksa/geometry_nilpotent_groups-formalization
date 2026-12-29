module

public import QINilpotent.PaperI.GradedComparison.Coarse

/-! Convergence on fixed scaled inputs, simultaneously in the sample filter. -/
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
variable (F : Cocycle μ G d) {c : ℕ} {C : CentralFiltration e c}
    (P : Split C) (Q : Split D)
variable [FiniteDimensional ℝ L]
variable {B : Set G} {T : Set H} {K : ℕ}

noncomputable def map (ω : Ω) (g : G) := d.exp (F.b g ω)

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ M] [IsProbabilityMeasure μ] in
theorem map_normal (x : L) (n : ℕ) (ω : Ω) :
    Q.normal n (F.map ω (P.atScale n x)) = F.scaled P Q (dy n) x ω := by
  rw [map,Split.normal,d.exp.symm_apply_apply]
  rfl

variable {F P Q} {Φ : L → M} (s : F.Limit P Q Φ)

namespace Limit
include s

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ M] in
theorem pointwise (x : L) :
    Tendsto (fun z : ℕ × Ω => Q.normal z.1 (F.map z.2 (P.atScale z.1 x)))
      (samples μ) (𝓝 (Φ x)) := by
  simp only [map_normal]
  exact (s.fixed x).samples

end Limit
end Cocycle

end QINilpotent.PaperI.Scaling
