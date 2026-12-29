module

public import QINilpotent.PaperII.FaceOrbit.Generic

/-! An exponential lowering away from one face cannot carry a
weight lying off a second face back onto it. -/
@[expose] public section
namespace QINilpotent.PaperII.FaceOrbit
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}

theorem positive_of_outside (c : Chamber G D) (o : Outside G D J H)
    (a : X ∈ rootSpace G T α) (m : X ≠ 0) (n : α H < 0) : -α ∈ positive G D := by
  refine ⟨?_,mem_adjointWeights.mpr ⟨_,by rwa [neg_neg],m⟩⟩
  rw [LinearMap.neg_apply,neg_pos]
  rcases (c.regular.nonzero (fun e => n.ne (by rw [e,LinearMap.zero_apply])) a m).lt_or_gt with t|t
  · exact t
  have b : α ∈ positive G D := ⟨t,mem_adjointWeights.mpr
    ⟨_,c.torus.adj_root c.closed c.polar a,fun z =>
      m (ContinuousLinearMap.adjoint.injective (z.trans (map_zero _).symm))⟩⟩
  exact (n.not_ge (o.exact (simple_loss c b)).1).elim

theorem lower (c : Chamber G D) (o : Outside G D J H) : lowering G H ≤ lowering G D := by
  apply iSup_le
  rintro ⟨α,t⟩ X a
  by_cases m : X = 0
  · rw [m]; exact Submodule.zero_mem _
  have n := (positive_of_outside c o a m (by rwa [map_neg,neg_pos] at t)).1
  exact mem_lowering (by rwa [LinearMap.neg_apply,neg_pos] at n) a

theorem off (g : Generated G D μ) (i : I ⊆ nodes G D) :
    lowering G D ≤ preserving (piece μ I)ᗮ := by
  obtain ⟨Z,v⟩ := outside g.toChamber i
  apply lower_le
  intro α h X b x m y p
  rw [← ContinuousLinearMap.adjoint_inner_left]
  have z := g.torus.adj_root g.closed g.polar b
  rw [neg_neg] at z
  exact m _ ((Chart.nonnegative g.torus (g.exposes v) z
    (v.exact (simple_loss g.toChamber h)).1).2 _ p)

end QINilpotent.PaperII.FaceOrbit
