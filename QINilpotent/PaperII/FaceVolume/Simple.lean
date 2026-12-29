module

public import QINilpotent.PaperII.SymplecticCentre.Top

/-! The wedge of an independent family is non-zero. Supported chains vanish above the dimension of their support. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {m n s : ℕ} {u v w y z : L} {M N : Submodule ℝ L}
    {C : Chain L n} {p : Fin n → L} {A : L →L[ℝ] L}

theorem simple_ne (h : LinearIndependent ℝ p) : simple p ≠ 0 := by
  let b := Basis.span h
  obtain ⟨r,l⟩ := (Submodule.span ℝ (Set.range p)).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (Submodule.span ℝ (Set.range p)).injective_subtype)
  have f : r.toContinuousLinearMap ∘ p = b := by
    funext j
    have e := LinearMap.congr_fun l (b j)
    rw [show b j = _ from Basis.span_apply h j] at e ⊢
    exact e
  intro t
  have g := DFunLike.congr_fun t ((volumeForm b).compContinuousLinearMap r.toContinuousLinearMap)
  rw [simple_apply,ContinuousAlternatingMap.compContinuousLinearMap_apply,f,volume_self] at g
  exact one_ne_zero g

theorem part_above (h : finrank ℝ M < n) : part M n = ⊥ := by
  apply bot_unique
  apply part_le
  intro v m
  change simple v = 0
  apply ContinuousLinearMap.ext
  intro a
  change a v = 0
  apply a.toAlternatingMap.map_linearDependent
  intro l
  have k : LinearIndependent ℝ (fun j => (⟨v j,m j⟩ : M)) :=
    LinearIndependent.of_comp M.subtype l
  exact h.not_ge (by simpa using k.fintype_card_le_finrank)

omit [FiniteDimensional ℝ L] in
theorem frame_dimension (h : LinearIndependent ℝ p) : finrank ℝ (frame p) = n := by
  rw [frame,finrank_span_eq_card h,Fintype.card_fin]

end QINilpotent.PaperII.Higher
