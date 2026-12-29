module

public import QINilpotent.PaperII.ShortRoot.Conjugation

/-! A positive restricted root is an integral multiple of the unique node. The argument works with root heights throughout. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul RankOne

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}


theorem multiple (c : Chamber M D) (s : nodes M D = {α}) (p : β ∈ positive M D) :
    ∃ n : ℕ, 0 < n ∧ β = n • α := by
  apply by_sums c _ _ p
  · intro γ h
    rw [s,Set.mem_singleton_iff] at h
    exact ⟨1,by decide,by rw [h,one_smul]⟩
  rintro γ δ ⟨j,h,rfl⟩ ⟨l,g,rfl⟩
  exact ⟨j+l,by omega,(add_smul _ _ _).symm⟩

theorem single_or_double (c : Chamber M D) (s : nodes M D = {α}) (p : β ∈ positive M D) :
    β = α ∨ β = α+α := by
  obtain ⟨n,h,rfl⟩ := multiple c s p
  rcases Nat.eq_or_lt_of_le h with e|e
  · left
    rw [← e]; exact one_smul ℕ α
  right
  have a : α ∈ nodes M D := s.symm ▸ Set.mem_singleton _
  rw [← Nat.cast_smul_eq_nsmul ℝ] at p ⊢
  rw [proportional c a.1 p (by exact_mod_cast e),two_smul]

namespace Parameters
variable (d : Parameters M D α U)

noncomputable def band (n : ℕ) := (rootSpace M T (-(n • α))).comap d.lower

theorem mem_band : u ∈ d.band n ↔ d.lower u ∈ rootSpace M T (-(n • α)) := Iff.rfl

theorem band_change (a : A ∈ operators (Mstar M D)) (h : u ∈ d.band n) :
    d.change A u ∈ d.band n := by
  rw [d.mem_band,d.lower_change a]
  have z := (mem_Mstar.mp a).1.root d.closed (d.mem_band.mp h)
  have f : (mem_Mstar.mp a).1.twist (-(n • α)) = -(n • α) := by
    change (-(n • α)).comp _ = _
    rw [LinearMap.neg_comp,LinearMap.smul_comp]
    exact congrArg (fun x => -(n • x)) (d.fixes a)
  rwa [f] at z

include d in
theorem vanish (h : X ∈ lowering M D) (A : T) (z : α A = 0) : br A.val X = 0 := by
  induction h using raising_induction with
  | zero => rw [map_zero]
  | add X Y _ _ j k => rw [map_add,j,k,add_zero]
  | mem β k B b =>
    by_cases q : B = 0
    · rw [q,map_zero]
    have p : -β ∈ positive M D := ⟨by rwa [map_neg] at k,mem_adjointWeights.mpr ⟨_,by rwa [neg_neg],q⟩⟩
    obtain ⟨n,_,e⟩ := multiple d.toChamber d.single p
    have t : β A = 0 := by rw [← neg_neg β,e,LinearMap.neg_apply,LinearMap.smul_apply,z,smul_zero,neg_zero]
    rw [b.2,t,zero_smul]

end Parameters

end QINilpotent.PaperII.Short
