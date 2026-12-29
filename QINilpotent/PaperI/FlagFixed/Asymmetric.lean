module

public import QINilpotent.PaperI.FlagFixed.Equivariance

/-! Paper I §6, the asymmetric weights. All positive jumps of the response are among the selected invariant levels, so no weight was lost. -/
@[expose] public section
namespace QINilpotent.PaperI.Flag
open Module Set
open Filter Topology Metric MeasureTheory Measure PaperII.Degree
open scoped ContDiff

variable {V Z : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {t : Triple V Z} {θ : ℝ}

structure Asymmetric (t : Triple V Z) (θ : ℝ) where
  pos : 0 < θ
  lt : θ < 1
  b : Height V
  positive : ∀ x, 0 < b.val x
  upper : ∀ {x y z}, t.T x y z ≠ 0 → b.val x + θ * (b.val y + b.val z) ≤ 1
  detect : ∀ x, b.val x < 1 → ∃ y z, t.T x y z ≠ 0 ∧ b.val x + θ * (b.val y + b.val z) = 1

def Asymmetric.balance (d : Asymmetric t θ) : Balance t :=
  ⟨θ,d.pos,d.lt,d.b,d.b.val,fun _ _ => le_max_right _ _,d.upper,d.detect⟩

theorem asymmetric [FiniteDimensional ℝ V] (t : Triple V Z) (h : 0 < θ) (l : θ < 1) :
    ∃ d : Asymmetric t θ, ∀ g, Symmetry t g → ∀ x, d.b.val (g x) = d.b.val x := by
  classical
  let f := (finite_possible t).inter_of_left {S | Invariant t S}
  let s := f.toFinset
  have inv : ∀ S ∈ s, Invariant t S := fun _ hS => (f.mem_toFinset.mp hS).2
  obtain ⟨u,e⟩ := Trial.fixed t s h
  let v := Trial.ofCube s u
  let b := v.response t θ
  have total : v.a = b.total s := e
  have n : ∀ x, 0 ≤ b.val x := v.nonneg _ _
  have sub : ∀ x, v.a x ≤ b.val x := by rw [total]; exact b.subtotal s n
  have g : ∀ x y, v.a x - v.a y ≤ max 0 (b.val x - b.val y) := by
    rw [total]
    exact b.contract s n
  obtain ⟨p,hp,a,c⟩ := v.as_balance t h l sub g
  have sym : ∀ g, Symmetry t g → ∀ x, b.val (g x) = b.val x :=
    fun _ m => Trial.equivariant θ m (Trial.symmetric inv u m)
  have all (S : Submodule ℝ V) (q : 0 < b.jump S) : S ∈ s := by
    have d := b.jump_level S q
    apply f.mem_toFinset.mpr
    refine ⟨⟨p,b.inner S,b.inner_top S,?_⟩,fun g m x => ?_⟩
    · rw [show p.b = b from c,d]
    · rw [← d,b.mem_level,b.mem_level,sym g m]
  have r : p.a = b.val := a.trans (total.trans (funext (b.reconstruct s n all)))
  have ub := @p.upper
  have dt := p.detect
  rw [hp,show p.b = b from c,r] at ub dt
  exact ⟨⟨h,l,b,v.positive t h l sub,ub,dt⟩,sym⟩

end QINilpotent.PaperI.Flag
