module

public import QINilpotent.PaperII.Path.Angle

/-! Reflection in the new first node adds that node to
the sum. Positivity and absence of a double pass to the new sum. -/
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

theorem mirror_root (c : Chamber G D) (a : α ∈ positive G D) (m : ξ ∈ adjointWeights G T) :
    mirror α ξ ∈ adjointWeights G T := by
  obtain ⟨X,u⟩ := unit_exists a
  obtain ⟨Y,y,n⟩ := mem_adjointWeights.mp m
  have t := u.normalises c (ne_of_positive a)
  rw [← u.twist c (ne_of_positive a)]
  exact mem_adjointWeights.mpr ⟨_,t.root c.closed y,fun h =>
    n (rot_injective t.orthogonal (h.trans (map_zero _).symm))⟩

theorem Angle.reflect (w : Angle α η) : mirror α (-η) = -(α+η) := by
  rw [mirror,LinearMap.neg_apply,w.one,one_smul,neg_add,sub_eq_add_neg,add_comm]

theorem Angle.root (w : Angle α η) (c : Chamber G D)
    (a : α ∈ positive G D) (r : η ∈ positive G D) : α + η ∈ positive G D :=
  ⟨add_pos a.1 r.1,w.reflect ▸ mirror_root c a r.2⟩

theorem Angle.reduced (w : Angle α η) (c : Chamber G D)
    (a : α ∈ positive G D) (r : Reduced G η) : Reduced G (α+η) := by
  intro t
  apply r
  have e := mirror_root c a t
  have v : mirror α (-(α+η)) = -η := by
    rw [← w.reflect,mirror_twice (ne_of_positive a)]
  rw [neg_add,show ∀ x : T →ₗ[ℝ] ℝ, mirror α (x+x) = mirror α x + mirror α x from
    fun x => by rw [mirror,mirror,LinearMap.add_apply,add_smul]; abel,v,← neg_add] at e
  exact e

theorem Angle.head (w : Angle α η) (a : α ≠ 0) (r : η ≠ 0) :
    α (sharp T (α+η)) = 2 * factor (α+η) := by
  have t : α (sharp T α) = 2 * factor α := by unfold factor; ring
  rw [map_add,map_add,t,w.pair r,w.length a r,w.ratio a r]
  ring

end QINilpotent.PaperII.Path
