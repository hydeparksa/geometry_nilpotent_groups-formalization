module

public import QINilpotent.PaperI.LoopQuadratic.Prefix
public import QINilpotent.PaperI.LoopQuadratic.Bilinear

/-! The raw quadratic and strictly subquadratic bounds following from the rebase law. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {Ω G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] {B : Set G} {u v : G → G → Ω → ℝ}
variable [TopologicalSpace G] (O : Origins μ G)
    {U V : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    {x : G → Ω → U} {y : G → Ω → V}
    (hy : OnCompacts μ y)
    (hx : OnCompacts μ x)
    (add : ∀ a b, x (a*b) =ᵐ[μ] fun ω => x a ω + x b (O.move a ω))
    [FiniteDimensional ℝ U]
    (small : ∀ B : Set G, IsCompact B →
      ∀ l : Dual ℝ U, Small B (fun g => lpNorm (fun ω => l (x g ω)) (2*2) μ))
variable {k : G → Ω → ℝ} (m : OnCompacts μ k)
    (one : k 1 =ᵐ[μ] 0) (A : U →ₗ[ℝ] Dual ℝ V)
    (step : ∀ g h, k (g*h) =ᵐ[μ] fun ω =>
      k g ω + k h (O.move g ω) + A (x g ω) (y h (O.move g ω)))

include hy hx add small m one step

theorem rebase_growth :
    WordPower (fun g p => lpNorm (k g) p μ) 2 ∧
    Subquadratic (fun g p => lpNorm (k g) p μ) := by
  let d := fun g h ω => k h (O.move g ω) + A (x g ω) (y h (O.move g ω))
  have hs (g h : G) : k (g*h) =ᵐ[μ] fun ω => k g ω + d g h ω := by
    simpa only [add_assoc] using step g h
  have hd (B : Set G) (hB : IsCompact B) : StepCost μ B d :=
    (StepCost.shift O hB m LinearMap.id).add (StepCost.bilinear O hB hy hx add (small B hB) A)
  have hm (g : G) : HasMoments μ (k g) := m.all LinearMap.id g
  exact ⟨quadratic_power hm one hs hd,quadratic_little hm one hs hd⟩

end QINilpotent.PaperI.Loops
