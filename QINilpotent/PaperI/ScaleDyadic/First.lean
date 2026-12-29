module

public import QINilpotent.PaperI.ScaleDyadic.Little

/-! Scalar tests on the first logarithmic layer, with the supremum outside the moment norm. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {Ω G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ExpChart H M}

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace G]
    {m : ℕ} {D : CentralFiltration d m}
    [FiniteDimensional ℝ M] [IsProbabilityMeasure μ]

namespace Cocycle
variable (F : Cocycle μ G d) (Q : Split D)
variable (e : ExpChart G L)
variable [FiniteDimensional ℝ L] (A : L →ₗ[ℝ] M)

noncomputable def defect (u : Dual ℝ M) (g : G) (ω : Ω) :=
  u (Q.pr 0 (F.b g ω)) - u (A (e.exp.symm g))

def Sublinear := ∀ u : Dual ℝ M, ∀ B : Set G, IsCompact B → ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ →
  Small B (fun g => lpNorm (F.defect Q e A u g) p μ)

omit [FiniteDimensional ℝ L] in
theorem defect_mem (u : Dual ℝ M) (g : G) : HasMoments μ (F.defect Q e A u g) :=
  (((F.moments g).linear (Q.pr 0)).linear u).sub (.const _)

omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ L] [FiniteDimensional ℝ M] in
theorem piece_eq (u : Dual ℝ M) (n : ℕ) (x : L) (ω : Ω) :
    u (F.piece Q e 0 n x ω) = dy n • F.defect Q e A u (atRay e n x) ω + u (A x) := by
  simp only [piece,ray,Q.pr_dil,zero_add,pow_one,defect,atRay,e.exp.symm_apply_apply,
    map_smul,smul_sub,dy,inv_smul_smul₀ (radius_pos n).ne',sub_add_cancel]

theorem first_limit (h : F.Sublinear Q e A) (x : L) :
    MomentLimit μ (atTop ×ˢ 𝓝 x) (fun z : ℕ × L => F.piece Q e 0 z.1 z.2) (A x) := by
  apply MomentLimit.coordinates
  intro u
  have hh := small_ray e (F.defect_mem Q e A u) (h u) x
  have ha : Continuous (fun z => u (A z)) :=
    u.continuous_of_finiteDimensional.comp A.continuous_of_finiteDimensional
  have hr := hh.add (MomentLimit.deterministic ((ha.tendsto x).comp tendsto_snd))
  rw [zero_add] at hr
  apply hr.congr
  exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => (F.piece_eq Q e A u _ _ _).symm

theorem ray_limit (b : F.LocallyBounded) (h : F.Sublinear Q e A) (x : L) :
    MomentLimit μ (atTop ×ˢ 𝓝 x) (fun z : ℕ × L => F.ray Q e z.1 z.2) (A x) :=
  F.propagate Q e b (F.first_limit Q e A h x)

end Cocycle

end QINilpotent.PaperI.Scaling
