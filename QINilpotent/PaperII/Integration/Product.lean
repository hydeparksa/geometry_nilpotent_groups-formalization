module

public import QINilpotent.PaperII.Integration.Primitive
public import QINilpotent.PaperII.Integration.Velocity
public import QINilpotent.PaperII.Contact.Velocity

/-! Integrating constant velocity from a variable initial point shows
that the exponential chart has polynomial multiplication. -/
@[expose] public section
namespace QINilpotent.PaperII.Integration
open Module Filter Topology Set
open scoped ContDiff

variable {G L : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {c : ℕ} (C : CentralFiltration e c)
    {x y u v : L} {j : ℕ}
    [FiniteDimensional ℝ L]
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {a : E × ℝ → L} {b : E → L}

include C

theorem solve_exp (p : PolynomialMap a) (q : PolynomialMap b) :
    ∃ f : E × ℝ → L, PolynomialMap f ∧ (∀ x, f (x,0) = b x) ∧
      ∀ x t, e.leftVelocity (fun s => e.exp (f (x,s))) (a (x,t)) t := by
  obtain ⟨f,h,o,d⟩ := solve C p q
  exact ⟨f,h,o,fun x t => velocity C.smooth (d x t)⟩

theorem product : PolynomialMap e.product := by
  have p := PolynomialMap.linear ((LinearMap.snd ℝ L L).comp (LinearMap.fst ℝ (L × L) ℝ))
  obtain ⟨f,h,o,d⟩ := solve_exp C p (PolynomialMap.linear (LinearMap.fst ℝ L L))
  have eq : e.product = fun z => f (z,1) := by
    funext z
    have r := unique C (f := fun t => e.exp (f (z,t)))
      (g := fun t => e.exp z.1 * e.exp (t • z.2)) (a := fun _ => z.2)
      (by simp [o,e.zero]) (d z) (Stratified.line_velocity e _ _) 1
    apply e.exp.injective
    simpa [ExpChart.product] using r.symm
  rw [eq]
  exact h.comp (PolynomialMap.identity.pair (.const _))

theorem line (v : L) : PolynomialMap (fun p : L × ℝ => e.product (p.1,p.2 • v)) := by
  exact (product C).comp ((PolynomialMap.linear (LinearMap.fst ℝ L ℝ)).pair
    ((PolynomialMap.linear (LinearMap.snd ℝ L ℝ)).smul (.const _)))

end QINilpotent.PaperII.Integration
