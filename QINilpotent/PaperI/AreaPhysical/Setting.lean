module

public import QINilpotent.PaperI.AreaWindow.Basic
public import QINilpotent.PaperI.PowerMark.Range

/-! A scalar additive increment on the physical subgroup and its velocity on exponential lines. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure
open PaperII

variable {A M : Type*} [Group A] [TopologicalSpace A]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {d : ExpChart A M} {J : Subgroup A} {N : Submodule ℝ M}
    {T : Action A (Hilbert μ)} {f : A → Hilbert μ} {α : M → Hilbert μ}

structure PhysicalRow (d : ExpChart A M) (T : Action A (Hilbert μ)) (J : Subgroup A)
    (N : Submodule ℝ M) (f : A → Hilbert μ) (α : M → Hilbert μ) : Prop where
  continuous : ContinuousOn f J
  add : ∀ g ∈ J, ∀ h ∈ J, f (g*h) = f g + T.T g (f h)
  velocity : ∀ Z ∈ N, ∀ g ∈ J, HasDerivAt (fun t : ℝ => f (g * d.exp (t • Z))) (T.T g (α Z)) 0
  moments : ∀ Z ∈ N, PolyMoments μ (α Z)
  centred : ∀ Z ∈ N, ∀ y : Hilbert μ, (∀ g ∈ J, T.T g y = y) → ⟪α Z,y⟫ = 0

variable {G L V : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {π : G →* A} {X : L} {Z : M}

namespace PhysicalRow
variable (h : PhysicalRow d T J N f α)
include h

theorem cont (hπ : Continuous π) (into : ∀ g, π g ∈ J) : Continuous (f ∘ π) :=
  h.continuous.comp_continuous hπ into

omit [MetricSpace G] in
theorem additive (into : ∀ g, π g ∈ J) : Scaling.Additive (pull T π) (f ∘ π) := by
  intro g k
  rw [Function.comp_apply,map_mul,h.add _ (into _) _ (into _)]
  rfl

theorem along (into : ∀ g, π g ∈ J) (hZ : Z ∈ N)
    (phys : ∀ t : ℝ, π (e.exp (t • X)) = d.exp (t • Z)) :
    Velocity e (pull T π) X (f ∘ π) (α Z) := by
  intro g
  simp only [Function.comp_apply,map_mul,phys]
  exact h.velocity Z hZ _ (into _)

omit [MetricSpace G] in
theorem orthogonal (onto : J ≤ π.range) (hZ : Z ∈ N) :
    α Z ∈ (Space.fixed (pull T π) ⊤).Wᗮ := by
  apply (Submodule.mem_orthogonal' _ _).mpr
  intro y hy
  apply h.centred _ hZ y
  intro g hg
  obtain ⟨k,rfl⟩ := onto hg
  exact hy k (Subgroup.mem_top _)

end PhysicalRow

theorem return_window_iff (phys : ∀ t : ℝ, π (e.exp (t • X)) = d.exp (t • Z))
    {a s : ℝ} {x : Hilbert μ} {p b : ℕ → Hilbert μ} :
    ReturnWindow e (pull T π) X a s x p b ↔ ReturnWindow d T Z a s x p b := by
  have he (n : ℕ) : HasLine e (pull T π) X (p n) (b n) ↔ HasLine d T Z (p n) (b n) := by
    simp only [HasLine,pull,MonoidHom.comp_apply,phys]
  exact ⟨fun h => ⟨h.velocity,fun n => (he n).mp (h.derivative n),h.primitive,h.residual⟩,
    fun h => ⟨h.velocity,fun n => (he n).mpr (h.derivative n),h.primitive,h.residual⟩⟩

end QINilpotent.PaperI.Areas
