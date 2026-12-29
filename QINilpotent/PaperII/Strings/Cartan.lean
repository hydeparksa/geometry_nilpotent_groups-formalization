module

public import QINilpotent.PaperII.Strings.Mirror
public import QINilpotent.PaperII.Strings.Reduced

/-! Integral Cartan numbers and the only possible multiple of
a positive root. The commutator norm identity needs no normalisation. -/
@[expose] public section
namespace QINilpotent.PaperII.Strings
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}

theorem cartan (c : Chamber G D) (a : α ∈ positive G D) (b : β ∈ adjointWeights G T) :
    ∃ j : ℤ, β (coroot α) = j := by
  obtain ⟨X,u⟩ := unit_exists a
  obtain ⟨Y,m,n⟩ := mem_adjointWeights.mp b
  exact (u.commutator c (ne_of_positive a)).integral (m.2 (coroot α)) n

theorem horizontal_integer (c : Chamber G D) (a : α ∈ positive G D) (b : μ ∈ hWeights T) :
    ∃ j : ℤ, μ (coroot α) = j := by
  obtain ⟨X,u⟩ := unit_exists a
  obtain ⟨y,m,n⟩ := mem_weights.mp b
  exact (u.horizontal c (ne_of_positive a)).integral (mem_hSpace.mp m (coroot α)) n

theorem proportional (c : Chamber G D) (a : α ∈ positive G D)
    (b : r • α ∈ positive G D) (d : 1 < r) : r = 2 := by
  obtain ⟨j,e⟩ := cartan c b a.2
  rw [LinearMap.neg_apply,neg_eq_iff_eq_neg] at e
  have t := coroot_value (ne_of_positive b)
  rw [LinearMap.smul_apply,smul_eq_mul,e] at t
  have p : 0 < -(j : ℝ) := pos_of_mul_pos_right (t.symm ▸ zero_lt_two) (by linarith)
  have l : -(j : ℝ) < 2 := by nlinarith
  have w : -j = 1 := by
    have x : (0 : ℤ) < -j := by exact_mod_cast p
    have y : -j < 2 := by exact_mod_cast l
    omega
  rw [← Int.cast_neg,w,Int.cast_one,mul_one] at t
  exact t

theorem mult_norm (c : Chamber G D) (a : X ∈ rootSpace G T (-α))
    (b : Y ∈ rootSpace G T (-β)) :
    frob (br X Y) (br X Y) - frob (br (X†) Y) (br (X†) Y) =
      -(β (sharp T α)) * frob X X * frob Y Y := by
  rw [frob_br X,frob_br (X†),ContinuousLinearMap.adjoint_adjoint,← map_sub,
    br_jacobi,add_sub_cancel_right,c.torus.root_commutator c.closed c.polar a,
    map_smul br,LinearMap.smul_apply,b.2,LinearMap.neg_apply,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul]
  ring

theorem brackets_vanish (c : Chamber G D) (a : X ∈ rootSpace G T (-α))
    (b : Y ∈ rootSpace G T (-β)) (h : br (X†) Y = 0) (o : β (sharp T α) = 0) :
    br X Y = 0 := by
  have m := mult_norm c a b
  rw [h,o,map_zero,sub_zero,neg_zero,zero_mul,zero_mul] at m
  exact frob_zero m

end QINilpotent.PaperII.Strings
