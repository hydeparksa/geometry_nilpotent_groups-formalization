module

public import QINilpotent.PaperII.ShortJacobi.Cross

/-! Cyclic symmetry reduces the norm of the Jacobi sum to one diagonal term and two identical cross terms. -/
@[expose] public section
namespace QINilpotent.PaperII.Spherical
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff


namespace Contraction
variable {V κ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype κ]

noncomputable def piece (u v : V) := ⟪u,u⟫ + 2 * ⟪u,v⟫

theorem tri (u v w : V) : ‖u + v + w‖^2 = piece u v + piece v w + piece w u := by
  simp only [← real_inner_self_eq_norm_sq,piece,inner_add_left,inner_add_right]
  rw [real_inner_comm v u,real_inner_comm w v,real_inner_comm u w]
  ring

theorem rotate (F : κ → κ → κ → ℝ) :
    ∑ i, ∑ j, ∑ k, F j k i = ∑ i, ∑ j, ∑ k, F i j k := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem vanish (f : κ → κ → κ → V)
    (a : ∀ i, ∑ j, ∑ k, piece (f i j k) (f j k i) = 0)
    (i j k : κ) : f i j k + f j k i + f k i j = 0 := by
  let F (i j k : κ) := piece (f i j k) (f j k i)
  have t : ∑ i, ∑ j, ∑ k, F i j k = 0 := Finset.sum_eq_zero (fun i _ => a i)
  have z : ∑ i, ∑ j, ∑ k, ‖f i j k + f j k i + f k i j‖^2 = 0 := by
    simp only [tri,Finset.sum_add_distrib]
    rw [rotate (fun i j k => F j k i),rotate F,t,zero_add,zero_add]
  have e : ∑ j, ∑ k, ‖f i j k + f j k i + f k i j‖^2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (by intros; positivity)).mp z i (Finset.mem_univ _)
  have m : ∑ k, ‖f i j k + f j k i + f k i j‖^2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (by intros; positivity)).mp e j (Finset.mem_univ _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (by intros; positivity)).mp m k (Finset.mem_univ _)))

end Contraction

end QINilpotent.PaperII.Spherical
