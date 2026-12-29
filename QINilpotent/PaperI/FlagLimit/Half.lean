module

public import QINilpotent.PaperI.FlagLimit.Splitting

/-! The first slot at weight one half is detected on the half and full layers. -/
@[expose] public section
namespace QINilpotent.PaperI.Flag
open Module Set
open Filter Topology

variable {V Z : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {ι : Type*} {t : Triple V Z}
namespace Frame
variable (f : Frame t ι)

theorem half_pair {x : V} (hx : x ∈ f.layer (1/2)) (nx : x ≠ 0) :
    ∃ j k, f.w j = 1/2 ∧ f.w k = 1 ∧ f.leading.T x (f.e j) (f.e k) ≠ 0 := by
  have b : f.d.b.val x < 1 := by
    apply lt_of_le_of_ne (f.d.b.top x)
    intro q
    have m := f.first_le (f.d.top_iff.mp q)
    apply nx
    apply f.e.repr.injective
    ext i
    rw [map_zero,zero_apply]
    by_contra n
    exact (by norm_num : (1/2 : ℚ) ≠ 1) ((f.layer_mem.mp hx i n).symm.trans (f.layer_mem.mp m i n))
  obtain ⟨j,k,n,e⟩ := f.witnesses x b
  by_cases v : f.leading.T (f.e j) (f.e k) x = 0
  · have m : f.leading.T (f.e k) (f.e j) x ≠ 0 := by
      intro r
      have c := f.leading.cyclic x (f.e j) (f.e k)
      rw [v,f.leading.skew (f.e k),r,neg_zero,add_zero,add_zero] at c
      exact n c
    have r : f.leading.T x (f.e k) (f.e j) ≠ 0 := by
      rw [f.leading.skew]
      exact neg_ne_zero.mpr n
    rw [add_comm (f.d.b.val (f.e j))] at e
    obtain ⟨a,u⟩ := f.pair_weights hx r e m
    exact ⟨k,j,a,u,r⟩
  · obtain ⟨a,u⟩ := f.pair_weights hx n e v
    exact ⟨j,k,a,u,n⟩

theorem half_zero {x : V} (hx : x ∈ f.layer (1/2))
    (h : ∀ y ∈ f.layer (1/2), ∀ z ∈ f.layer 1, f.leading.T x y z = 0) : x = 0 := by
  by_contra n
  obtain ⟨j,k,u,v,r⟩ := f.half_pair hx n
  exact r (h _ (f.in_layer u) _ (f.in_layer v))

theorem half_injective : Function.Injective (fun x : f.layer (1/2) =>
    fun (y : f.layer (1/2)) (z : f.layer 1) => f.leading.T x.val y.val z.val) := by
  intro x w h
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply f.half_zero ((f.layer _).sub_mem x.property w.property)
  intro y hy z hz
  simp only [map_sub,LinearMap.sub_apply,sub_eq_zero]
  exact congrFun (congrFun h ⟨y,hy⟩) ⟨z,hz⟩

end Frame

end QINilpotent.PaperI.Flag
