module

public import QINilpotent.PaperI.TwoLetters.Doubling

/-! The second difference bounds the remainder after n steps of a spatial isometry. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : Type*} [Group G] {S : Action G (Hilbert μ)}
    (T : Spatial S) (g : G) {x : Hilbert μ} (hx : All x)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p ≠ ∞)
namespace Spatial
include T hx hp ht

theorem difference_bound (n : ℕ) :
    size p (S.T (g^n) x - x - (n : ℝ) • (S.T g x - x)) ≤
      (n : ℝ)^2 * size p (S.T g (S.T g x - x) - (S.T g x - x)) := by
  let v := S.T g x - x
  let w := S.T g v - v
  let r (n : ℕ) := S.T (g^n) x - x - (n : ℝ) • v
  have hr (n : ℕ) : All (r n) := ((T.all _ hx).sub hx).sub (((T.all _ hx).sub hx).smul _)
  have he (n : ℕ) : r (n+1) = S.T g (r n) + (n : ℝ) • w := by
    unfold r w
    rw [pow_succ',S.mul,Nat.cast_succ,add_smul,one_smul,map_sub,map_sub,map_smul (S.T g),smul_sub _ (S.T g v)]
    unfold v
    abel
  change size p (r n) ≤ _ * size p w
  induction n with
  | zero => simp [r,zero]
  | succ n ih =>
    rw [he]
    refine (size_add (T.all _ (hr n)) hp ht _).trans ?_
    rw [T.size_eq,size_smul,abs_of_nonneg (Nat.cast_nonneg _),Nat.cast_succ]
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    nlinarith [positive p w,mul_nonneg hn (positive p w)]

end Spatial

end QINilpotent.PaperI.Scaling
