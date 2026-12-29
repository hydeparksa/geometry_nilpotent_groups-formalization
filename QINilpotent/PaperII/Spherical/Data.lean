module

public import QINilpotent.PaperII.ImageSource.First
public import QINilpotent.PaperII.ShortTop.Absolute
public import QINilpotent.PaperII.ShortRoot.Bands

/-! The rank-one highest line and a symmetric identification with the contragredient module. -/
@[expose] public section
namespace QINilpotent.PaperII.Spherical
open Module Set
open Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule
open SymbolLoss
open Images

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Z J J' K : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {r : ℝ}

structure Context (M : Subgroup (V ≃ₗ[ℝ] V)) (Y : T) (μ α : T →ₗ[ℝ] ℝ)
    (x : V) : Prop extends Summit M Y μ x where
  single : nodes M Y = {α}

structure Reversal (M : Subgroup (V ≃ₗ[ℝ] V)) (J : V →L[ℝ] V) : Prop where
  symm : J† = J
  square : ∀ v, J (J v) = v
  twist : ∀ X ∈ derived (alg M), ∀ v, J (X v) = -(X†) (J v)

namespace Context
variable (d : Context M Y μ α x)
include d

theorem node : α ∈ nodes M Y := by rw [d.single]; exact Set.mem_singleton _

theorem pos : α ∈ positive M Y := d.node.1

theorem ne : α ≠ 0 := ne_of_positive d.pos

theorem active : α ∈ Span.active M Y μ := by
  obtain ⟨β,a,b⟩ := d.component Subset.rfl (Set.nonempty_of_mem d.node) (fun _ _ _ a _ => a)
  rw [d.single,Set.mem_singleton_iff] at a
  exact a ▸ b

theorem mark_positive : 0 < μ (coroot α) := (d.active_iff d.pos).mp d.active

theorem derived_coroot : (coroot α).val ∈ derived (alg M) := by
  obtain ⟨X,h,n⟩ := mem_adjointWeights.mp d.pos.2
  exact Submodule.smul_mem _ (factor α)⁻¹ (sharp_derived d.torus d.closed d.polar h n)

theorem low (m : X ∈ rootSpace M T (-α)) : X ∈ derived (alg M) :=
  root_derived d.torus.le m (neg_ne_zero.mpr d.ne)

theorem high (m : X ∈ rootSpace M T (-α)) : X† ∈ derived (alg M) :=
  (stable_alg d.closed d.polar).derived_stable (d.low m)

end Context

end QINilpotent.PaperII.Spherical
