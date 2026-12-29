module

public import QINilpotent.Common.ManifoldOrigin.Adjoint

/-! Differentiating iterated commutators gives a uniform nilpotence bound for the adjoint differences. -/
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

namespace Origin
variable (o : Origin E G)

theorem adj_one : o.adj 1 = 1 := by
  have b := o.adj_has 1
  simp only [inv_one,one_mul,mul_one] at b
  exact b.unique o.point_based

theorem adj_mul (g h : G) : o.adj (g*h) = o.adj h * o.adj g := by
  have e := (o.adj_has g).conj h
  have a := o.adj_has (g*h)
  simp only [mul_inv_rev,mul_assoc] at a e
  exact a.unique e

theorem iterated (g : G) (n : ℕ) :
    ∃ f : E → G, o.Based f 0 ((o.adj g - 1)^n) ∧
      ∀ z, f z ∈ (⊤ : Subgroup G).lowerCentralSeries n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ⟨o.point,o.point_based,fun z => by rw [Subgroup.lowerCentralSeries_zero]; trivial⟩
  | succ n ih =>
    obtain ⟨f,b,h⟩ := ih
    refine ⟨fun z => g⁻¹ * f z * g * (f z)⁻¹,?_,?_⟩
    · rw [pow_succ',sub_mul,one_mul,sub_eq_add_neg]
      exact (b.conj g).mul b.inv
    intro z
    rw [Subgroup.lowerCentralSeries_succ,Subgroup.commutator_comm]
    have a := Subgroup.commutator_mem_commutator
      (show g⁻¹ ∈ (⊤ : Subgroup G) by trivial) (h z)
    rwa [commutatorElement_def,inv_inv] at a

theorem unipotent [Group.IsNilpotent G] (g : G) :
    (o.adj g - 1)^Group.nilpotencyClass G = 0 := by
  obtain ⟨f,b,h⟩ := o.iterated g (Group.nilpotencyClass G)
  rw [Subgroup.lowerCentralSeries_nilpotencyClass] at h
  have n : f = fun _ => 1 := funext (fun z => Subgroup.mem_bot.mp (h z))
  subst f
  exact b.has.unique (hasFDerivAt_const _ _)

end Origin

end QINilpotent.SmoothExp
