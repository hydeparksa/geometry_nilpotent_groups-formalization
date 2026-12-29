module

public import QINilpotent.PaperI.ListKernel.Shifts
public import QINilpotent.Common.Homomorphism

/-! Dyadic changes of scale in exponential coordinates. Their logarithms are
linear automorphisms, with no freeness assumption on the group. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure PaperII
open scoped CompactlySupported ContDiff

structure DyadicLaw (G : Type*) [Group G] [TopologicalSpace G] where
  act : ℤ → G →* G
  cont : ∀ i, Continuous (act i)
  zero : ∀ g, act 0 g = g
  add : ∀ i j g, act (i+j) g = act i (act j g)

variable {G : Type*} [Group G] [TopologicalSpace G]
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G}

namespace DyadicLaw

variable (σ : DyadicLaw G)

theorem inv (i : ℤ) (g : G) : σ.act (-i) (σ.act i g) = g := by
  rw [← σ.add,neg_add_cancel,σ.zero]

theorem cancel (i : ℤ) (g : G) : σ.act i (σ.act (-i) g) = g := by
  rw [← σ.add,add_neg_cancel,σ.zero]

theorem different (i j : ℤ) (g : G) : σ.act j (σ.act (i-j) g) = σ.act i g := by
  rw [← σ.add,add_sub_cancel]

noncomputable def homeo (i : ℤ) : G ≃ₜ G where
  toFun := σ.act i
  invFun := σ.act (-i)
  left_inv := σ.inv i
  right_inv := σ.cancel i
  continuous_toFun := σ.cont i
  continuous_invFun := σ.cont (-i)

variable (e : ExpChart G L)

noncomputable def linear (i : ℤ) := e.logHom e (σ.act i) (σ.cont i)

theorem linear_exp (i : ℤ) (x : L) : e.exp (σ.linear e i x) = σ.act i (e.exp x) :=
  e.exp_logHom _ _ _ _

theorem linear_mul (i j : ℤ) (x : L) :
    σ.linear e (i+j) x = σ.linear e i (σ.linear e j x) := by
  apply e.exp.injective
  simp only [linear_exp,σ.add]

theorem linear_inv (i : ℤ) (x : L) : σ.linear e (-i) (σ.linear e i x) = x := by
  apply e.exp.injective
  simp only [linear_exp,σ.inv]

theorem linear_injective (i : ℤ) : Function.Injective (σ.linear e i) :=
  Function.LeftInverse.injective (σ.linear_inv e i)

theorem linear_surjective (i : ℤ) : Function.Surjective (σ.linear e i) := by
  intro x
  exact ⟨σ.linear e (-i) x,e.exp.injective (by simp only [linear_exp,σ.cancel])⟩

end DyadicLaw

structure Shrinks (σ : DyadicLaw G) (e : ExpChart G L) (D ρ : ℝ) : Prop where
  nonneg : 0 ≤ D
  ratio : 0 ≤ ρ
  small : ρ < 1
  bound : ∀ i j : ℤ, i ≤ j → ∀ g : G,
    ‖e.exp.symm (σ.act (i-j) g)‖ ≤ D * decay ρ i j * ‖e.exp.symm g‖

end QINilpotent.PaperI.Transfer
