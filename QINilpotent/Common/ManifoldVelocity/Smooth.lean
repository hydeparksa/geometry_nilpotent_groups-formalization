module

public import QINilpotent.Common.ManifoldVelocity.Data

/-! Smooth dependence of the adjoint matrices and the left differential. -/
@[expose] public section
namespace QINilpotent.SmoothExp
open Filter Topology Set Module
open scoped ContDiff
open scoped Manifold
open Bundle Manifold Metric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G]
variable {x : F} {f h : F → G} {u : F → E}
variable {A B : F →L[ℝ] E}

namespace Origin
variable (o : Origin E G)

theorem adj_smooth (a : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f x) :
    ContDiffAt ℝ ∞ (fun z => o.adj (f z)) x := by
  let z : F × E := (x,0)
  have p : ContMDiffAt 𝓘(ℝ,F × E) 𝓘(ℝ,E) ∞ (fun y => f y.1) z :=
    a.comp z contDiffAt_fst.contMDiffAt
  have q : ContMDiffAt 𝓘(ℝ,F × E) 𝓘(ℝ,E) ∞ (fun y => o.point y.2) z :=
    o.at_zero.comp z contDiffAt_snd.contMDiffAt
  have b : ContDiffAt ℝ ∞ (Function.uncurry (fun v w => o.coord ((f v)⁻¹ * o.point w * f v))) z :=
    o.smooth_coord ((p.inv.mul q).mul p) (by simp [z,o.zero])
  exact b.fderiv (g := fun _ => 0) contDiffAt_const (by simp)

theorem vel_smooth (a : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f x) :
    ContDiffAt ℝ ∞ (o.vel f) x := by
  have p : ContMDiffAt 𝓘(ℝ,F × F) 𝓘(ℝ,E) ∞ (fun y => f y.1) (x,x) :=
    a.comp (x,x) contDiffAt_fst.contMDiffAt
  have q : ContMDiffAt 𝓘(ℝ,F × F) 𝓘(ℝ,E) ∞ (fun y => f y.2) (x,x) :=
    a.comp (x,x) contDiffAt_snd.contMDiffAt
  have b : ContDiffAt ℝ ∞ (Function.uncurry (fun v w => o.coord ((f v)⁻¹ * f w))) (x,x) :=
    o.smooth_coord (p.inv.mul q) (by simp)
  exact b.fderiv contDiffAt_id (by simp)

end Origin

end QINilpotent.SmoothExp
