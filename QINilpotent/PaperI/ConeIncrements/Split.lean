module

public import QINilpotent.PaperI.ConeIncrements.Homogeneous

/-! A closed subgroup containing the pure directions of a dilation-invariant closed subgroup contains all its directions. -/
@[expose] public section
namespace QINilpotent.PaperI.Cones
open Module Set
open PaperII Filter Topology NNReal Metric

variable {G W : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {D : Dilations G} {B : G → G}
    {p : G → W} {k : ℕ}
    [IsIsometricSMul G G] [LocallyCompactSpace G]
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {T : Triangular e} {I : Subgroup G}

omit [IsIsometricSMul G G] [LocallyCompactSpace G] [IsTopologicalGroup G] in
theorem split_directions (M : Grading T D) {N : Subgroup G}
    (ci : IsClosed (I : Set G)) (cn : IsClosed (N : Set G))
    (scale : ∀ r : ℝ, 0 < r → ∀ g ∈ I, D.δ r g ∈ I)
    (test : ∀ j v, M.pure j v → inLie e I v → inLie e N v)
    {v : L} (h : inLie e I v) : inLie e N v := by
  suffices ∀ j ≤ T.depth, ∀ x ∈ T.stage j, inLie e I x → inLie e N x from
    this 0 (Nat.zero_le _) v (by rw [T.start]; exact Submodule.mem_top) h
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self =>
    intro x hx _
    rw [T.stop,Submodule.mem_bot] at hx
    intro t
    simp [hx,e.zero]
  | of_succ j q ih =>
    intro x hx b
    obtain ⟨a,u,_,m,w,n⟩ := M.split_invariant q.le hx b ci scale
    simpa only [add_sub_cancel] using (test j a u m).add (ih _ w n) cn

def AdditiveOn (I : Subgroup G) (f : G → W) :=
  ∀ y ∈ I, ∀ x, f (y*x) = f y + f x

theorem ideal_zero (M : Grading T D) (b : Centred D B) (c : Continuous p) (e0 : p 1 = 0)
    (scale : ∀ r : ℝ, 0 < r → ∀ y, p (D.δ r y) = (r^k) • p y)
    (ci : IsClosed (I : Set G)) (di : ∀ r : ℝ, 0 < r → ∀ g ∈ I, D.δ r g ∈ I)
    (add : AdditiveOn I (relativeCoord B p)) {v : L} (h : inLie e I v) (t : ℝ) :
    relativeCoord B p (e.exp (t • v)) = 0 := by
  let f := relativeCoord B p
  have one : f 1 = 0 := by simp [f,relativeCoord,b.one,e0]
  have cont : Continuous f := c.comp (continuous_id.inv.mul b.lip.choose_spec.continuous)
  let N : Subgroup G := {
    carrier := {g | g ∈ I ∧ f g = 0}
    one_mem' := ⟨I.one_mem,one⟩
    mul_mem' := fun {x y} a d =>
      ⟨I.mul_mem a.1 d.1,(add x a.1 y).trans (by change f x + f y = 0; rw [a.2,d.2,zero_add])⟩
    inv_mem' := by
      intro x a
      refine ⟨I.inv_mem a.1,?_⟩
      have q : f (x*x⁻¹) = f x + f x⁻¹ := add x a.1 _
      rw [mul_inv_cancel,one,a.2,zero_add] at q
      exact q.symm }
  have closed : IsClosed (N : Set G) := ci.inter (isClosed_eq cont continuous_const)
  suffices inLie e N v from (this t).2
  apply split_directions M ci closed di _ h
  intro j a pure m s
  refine ⟨m s,line_zero b c e0 scale (M.line pure) ?_ s⟩
  intro u w
  rw [e.line]
  exact add _ (m u) _

end QINilpotent.PaperI.Cones
