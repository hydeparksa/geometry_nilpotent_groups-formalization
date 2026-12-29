module

public import QINilpotent.PaperI.SecondMotion.Area

/-! The long marking, the two residual spaces and the powers between the two lengths. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G U : Type*} [Group G] [AddCommGroup U] [Module ℝ U]
    {S : Action G (Hilbert μ)} {T : Spatial S} {D : Subgroup G} {B : U →ₗ[ℝ] Dual ℝ U}
namespace Motion
variable (m : Motion T D B) {g j k : ℝ → G}
    (hg : ∀ r, g r ∈ D) (hj : ∀ r, j r ∈ D) (hk : ∀ r, k r ∈ D)

structure TwoScales (B : U →ₗ[ℝ] Dual ℝ U) where
  A : Submodule ℝ U
  M : Submodule ℝ U
  N : Submodule ℝ U
  a : ℝ
  b : ℝ
  pos : 0 < a
  gap : a < b
  short : b < 1
  le : M ≤ N
  isotropic : ∀ u ∈ A, ∀ v ∈ A, B u v = 0
  kill : ∀ u ∈ M, ∀ v ∈ A ⊔ N, B u v = 0

namespace TwoScales
variable (w : TwoScales B)

def height := 1+w.b

def lower := max (1+w.a) (w.b+w.b)

theorem strict : w.lower < w.height := max_lt (by unfold height; linarith [w.gap])
  (by unfold height; linarith [w.short])

theorem positive : 0 < w.b := w.pos.trans w.gap

theorem on_A : ∀ u ∈ w.M, ∀ v ∈ w.A, B u v = 0 :=
  fun _ hu _ hv => w.kill _ hu _ (Submodule.mem_sup_left hv)

theorem on_N : ∀ u ∈ w.M, ∀ v ∈ w.N, B u v = 0 :=
  fun _ hu _ hv => w.kill _ hu _ (Submodule.mem_sup_right hv)

end TwoScales

structure Controlled (w : TwoScales B) (g : ℝ → G) : Prop where
  mem : ∀ r, g r ∈ D
  mark : RowCost μ 1 (fun r _ => m.a (g r))
  short : ModCost μ w.b w.A (fun r _ => m.a (g r))
  raw : RowCost μ 1 (fun r => m.f (g r))
  off : ModCost μ w.b w.M (fun r => m.f (g r))
  low : ModCost μ w.a w.N (fun r => m.f (g r))

end Motion

end QINilpotent.PaperI.Scaling
