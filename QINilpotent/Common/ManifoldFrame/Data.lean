module

public import QINilpotent.Common.ManifoldVelocity.Product
public import QINilpotent.Common.LocalScale.Theorem

/-! The corrected left differential. Its pullback under squaring is twice itself. -/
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
variable {o : Origin E G}

structure Frame (o : Origin E G) where
  factor : (E →L[ℝ] E) → (E →L[ℝ] E)
  smooth : ContDiff ℝ ∞ factor
  one : factor 1 = 1
  twice : ∀ g, factor (o.adj (g*g)) * (o.adj g + 1) = (2:ℝ) • factor (o.adj g)

theorem Origin.frame {n : ℕ} (u : ∀ g, (o.adj g - 1)^n = 0) : Nonempty (Frame o) := by
  obtain ⟨P,h,b⟩ := truncate n
  exact ⟨coefficient P,smooth_coefficient P,coefficient_one P h,
    fun g => by rw [o.adj_mul]; exact coefficient_square P b _ (u g)⟩

namespace Frame
variable (d : Frame o)

noncomputable def mat (g : G) := d.factor (o.adj g)

theorem mat_one : d.mat 1 = 1 := by rw [mat,o.adj_one,d.one]

theorem mat_smooth (a : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f x) :
    ContDiffAt ℝ ∞ (fun z => d.mat (f z)) x :=
  d.smooth.contDiffAt.comp x (o.adj_smooth a)

noncomputable def diff (f : F → G) (x : F) := (d.mat (f x)).comp (o.vel f x)

theorem diff_smooth (a : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f x) :
    ContDiffAt ℝ ∞ (d.diff f) x := (d.mat_smooth a).clm_comp (o.vel_smooth a)

theorem diff_point : d.diff o.point 0 = ContinuousLinearMap.id ℝ E := by
  rw [diff,o.zero,d.mat_one,o.vel_point]
  rfl

theorem diff_square (a : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f x) :
    d.diff (fun z => f z * f z) x = (2:ℝ) • d.diff f x := by
  rw [diff,diff,o.vel_square a,← ContinuousLinearMap.comp_assoc]
  have e : (d.mat (f x * f x)).comp (o.adj (f x) + 1) = (2:ℝ) • d.mat (f x) := d.twice _
  rw [e]
  rfl

end Frame

end QINilpotent.SmoothExp
