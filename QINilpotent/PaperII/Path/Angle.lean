module

public import QINilpotent.PaperII.Path.Route

/-! Once the last edge has been crossed, the same two
Cartan integers propagate backwards along the path. -/
@[expose] public section
namespace QINilpotent.PaperII.Path
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Edge

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}

structure Angle (α η : T →ₗ[ℝ] ℝ) : Prop where
  two : -α (coroot η) = 2
  one : -η (coroot α) = 1

theorem propagate (c : Chamber G D) (a : α ∈ positive G D) (b : β ∈ positive G D)
    (r : η ∈ positive G D) (s : α (sharp T β) < 0)
    (e : α (sharp T η) = α (sharp T β)) (l : factor β = 2 * factor η) :
    Angle α η := by
  have t := e.trans_lt s
  obtain ⟨n,u,np⟩ := integer c b a s
  obtain ⟨j,w,jp⟩ := integer c a r (by rwa [sharp_symm])
  have z : -α (coroot η) = 2 * n := by
    apply mul_right_cancel₀ (factor_pos (ne_of_positive r)).ne'
    rw [Edge.evaluate (ne_of_positive r),Edge.evaluate (ne_of_positive b),l] at e
    rw [← u]
    linarith
  have k := Edge.strict a r t
  rw [z,w] at k
  have v : 2 * n * j < 4 := by exact_mod_cast k
  have f : 2 * n < 4 := lt_of_le_of_lt (by simpa using Nat.mul_le_mul_left (2*n) jp) v
  have h : n = 1 := by omega
  rw [h] at v z
  have d : j = 1 := by omega
  exact ⟨by simpa using z,by simpa [d] using w⟩

theorem Angle.pair (w : Angle α η) (r : η ≠ 0) : α (sharp T η) = -(2 * factor η) := by
  rw [Edge.evaluate r,neg_eq_iff_eq_neg.mp w.two,neg_mul]

theorem Angle.ratio (w : Angle α η) (a : α ≠ 0) (r : η ≠ 0) :
    factor α = 2 * factor η := by
  have e := w.pair r
  rw [sharp_symm,Edge.evaluate a,neg_eq_iff_eq_neg.mp w.one,neg_one_mul] at e
  exact neg_injective e

theorem Angle.length (w : Angle α η) (a : α ≠ 0) (r : η ≠ 0) :
    factor (α+η) = factor η := by
  have t : α (sharp T α) = 2 * factor α := by unfold factor; ring
  have u : η (sharp T η) = 2 * factor η := by unfold factor; ring
  rw [factor,map_add,LinearMap.add_apply,map_add,map_add,t,u,sharp_symm η α,w.pair r,w.ratio a r]
  ring

end QINilpotent.PaperII.Path
