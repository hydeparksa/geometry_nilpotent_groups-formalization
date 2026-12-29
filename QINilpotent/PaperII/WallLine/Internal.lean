module

public import QINilpotent.PaperII.WallLine.Adjust

/-! The only non-neutral roots seen by compression to a
reduced wall are the two signs of its simple root. The difference
of any two wall weights is an integral multiple of that root. -/
@[expose] public section
namespace QINilpotent.PaperII.WallLine
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open FaceOrbit Wall Envelope

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}
variable {d : Data G D μ α}

namespace Data
variable (d : Data G D μ α)
include d

theorem step (r : β ∈ adjointWeights G T) (h : β = -(((k : ℝ) - n) • α))
    (p : n < k) : β = -α := by
  have a : (1 : ℝ) ≤ k - (n : ℝ) := by
    have e : (n : ℝ) + 1 ≤ k := by exact_mod_cast p
    linarith
  rcases a.eq_or_lt with t|t
  · rw [h,← t,one_smul]
  have b : ((k : ℝ) - n) • α ∈ positive G D := by
    refine ⟨?_,h ▸ r⟩
    rw [LinearMap.smul_apply,smul_eq_mul]
    exact mul_pos (zero_lt_one.trans t) d.node.1.1
  have e := proportional d.toChamber d.node.1 b t
  rw [h,e,two_smul] at r
  exact (d.reduced r).elim

theorem internal_root (r : β ∈ adjointWeights G T) (b : ν ∈ weights μ {α})
    (c : ν + β ∈ weights μ {α}) : β = 0 ∨ β = -α ∨ β = α := by
  obtain ⟨n,_,e⟩ := d.index b
  obtain ⟨k,_,f⟩ := d.index c
  rw [e] at f
  have t : β = -(((k : ℝ) - n) • α) := by
    rw [eq_sub_of_add_eq' f]
    ext H
    simp only [LinearMap.sub_apply,LinearMap.neg_apply,LinearMap.smul_apply,smul_eq_mul]
    ring
  rcases lt_trichotomy n k with h|h|h
  · exact .inr (.inl (d.step r t h))
  · exact .inl (by rw [t,h,sub_self,zero_smul,neg_zero])
  obtain ⟨Z,z,m⟩ := mem_adjointWeights.mp r
  have a : -β ∈ adjointWeights G T :=
    mem_adjointWeights.mpr ⟨_,d.torus.adj_root d.closed d.polar z,fun eq => m
      (by rw [← ContinuousLinearMap.adjoint_adjoint Z,eq,map_zero])⟩
  exact .inr (.inr (neg_injective (d.step a (by
    rw [t,neg_neg]
    ext H
    simp only [LinearMap.neg_apply,LinearMap.smul_apply,smul_eq_mul]
    ring) h)))

theorem invisible (l : Z ∈ rootSpace G T β) (r : β ≠ 0) (a : β ≠ -α) (b : β ≠ α) :
    compress (piece μ {α}) (piece μ {α}) Z = 0 := by
  by_cases z : Z = 0
  · rw [z,map_zero]
  have u := mem_adjointWeights.mpr ⟨Z,l,z⟩
  apply compress_zero
  intro x hx
  refine face_induction (motive := fun v => Z v ∈ (piece μ {α})ᗮ) hx ?_
    (by rw [map_zero]; exact Submodule.zero_mem _) ?_
  · intro ν m v w
    refine off_face d.torus.toCommuting ?_ (root_shift l w)
    exact fun h => (d.internal_root u m h).elim r (fun k => k.elim a b)
  intro x y g h
  rw [map_add]
  exact Submodule.add_mem _ g h

end Data

end QINilpotent.PaperII.WallLine
