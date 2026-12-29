module

public import QINilpotent.PaperI.VelocityLimits.Translation

/-! The stationary velocities and scalar logarithms of an actual cocycle. -/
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

namespace Cocycle
variable (F : Cocycle μ G d)

def Acts (S : Action G (Hilbert μ)) :=
  ∀ g u, (S.T g u : Ω → ℝ) =ᵐ[μ] u ∘ F.shift g

def Velocity (e : ExpChart G L) (θ : L →ₗ[ℝ] Values M (Hilbert μ)) :=
  ∀ a, Rate μ (fun t => F.b (e.exp (t • a))) (fun _ => 0) (rep (θ a))

noncomputable def row (l : Dual ℝ M) (g : G) : Hilbert μ :=
  ((F.moments g).linear l 2 (by simp)).toLp _

omit [TopologicalSpace G] in
theorem row_ae (l : Dual ℝ M) (g : G) :
    ⇑(F.row l g) =ᵐ[μ] fun ω => l (F.b g ω) := MemLp.coeFn_toLp _

omit [TopologicalSpace G] in
theorem row_one (l : Dual ℝ M) : F.row l 1 = 0 := by
  apply Lp.ext
  filter_upwards [F.row_ae l 1,F.one,Lp.coeFn_zero ℝ 2 μ] with ω h e z
  rw [h,e,map_zero,z]
  rfl

variable {F}

def Acts.spatial (r : F.Acts S) : Spatial S := ⟨F.shift,F.mp,r⟩

theorem Velocity.moments (v : F.Velocity e θ) (a : L) : HasMoments μ (rep (θ a)) :=
  (v a).velocity

theorem Velocity.all (v : F.Velocity e θ) (a : L) (l : Dual ℝ M) : All (θ a l) :=
  ((v.moments a).linear l).congr (rep_real (θ a) l).symm

theorem Velocity.origin [IsProbabilityMeasure μ] (v : F.Velocity e θ) (a : L) (l : Dual ℝ M) :
    HasDerivAt (fun t : ℝ => F.row l (e.exp (t • a))) (θ a l) 0 :=
  ((v a).linear l).origin (fun _ => F.row_ae _ _) (rep_real (θ a) l)

end Cocycle

end QINilpotent.PaperI.Scaling
