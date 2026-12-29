module

public import QINilpotent.PaperI.CostQuotient.Fixed

/-! A second displacement with a strict error term induces exact laws at the critical power. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : Type*} [Group G] {S : Action G (Hilbert μ)}
    (T : Spatial S) {h a : ℝ} {x y : ℝ → Hilbert μ} {g : ℝ → G}
variable {J : Subgroup (ℝ → G)}
    {K : (ℝ → G) → ℝ → Hilbert μ} {P : (ℝ → G) → (ℝ → G) → ℝ → Hilbert μ}

structure ScaleLaw (S : Action G (Hilbert μ)) (h : ℝ) (J : Subgroup (ℝ → G))
    (K : (ℝ → G) → ℝ → Hilbert μ)
    (P : (ℝ → G) → (ℝ → G) → ℝ → Hilbert μ) : Prop where
  bound : ∀ g ∈ J, K g ∈ budget μ h
  cross : ∀ g ∈ J, ∀ k ∈ J, P g k ∈ budget μ h
  second : ∀ g ∈ J, ∀ k ∈ J, Below h (moments (K (g*k) - (K g + translate S g (K k) + P g k)))
  left : ∀ g ∈ J, ∀ k ∈ J, ∀ j ∈ J, P (g*k) j = P g j + translate S g (P k j)
  right : ∀ g ∈ J, ∀ k ∈ J, ∀ j ∈ J, P g (k*j) = P g k + P g j

namespace ScaleLaw
variable (hL : ScaleLaw S h J K P)
noncomputable def lower (hL : ScaleLaw S h J K P) (g : J) :=
  atPower h (K g.val) (hL.bound _ g.property)

noncomputable def mixed (hL : ScaleLaw S h J K P) (g k : J) :=
  atPower h (P g.val k.val) (hL.cross _ g.property _ k.property)

theorem at_power (a b : J)
    (hs : ∀ s : J, s = a ∨ s = b →
      Below h (moments (K s.val)) ∧ Below h (moments (P s.val s.val))) :
    TwoLetters ((T.onPower h).comp J.subtype) hL.lower hL.mixed a b := by
  refine ⟨fun s => T.onPower_fixed s.val,?_,?_,?_,?_⟩
  · intro g k
    simp only [lower,mixed,MonoidHom.comp_apply,Subgroup.subtype_apply,T.onPower_apply,
      atPower_add,atPower_eq]
    exact hL.second _ g.property _ k.property
  · intro g k j
    simp only [mixed,MonoidHom.comp_apply,Subgroup.subtype_apply,T.onPower_apply,atPower_add]
    apply atPower_eq.mpr
    rw [Subgroup.coe_mul,hL.left _ g.property _ k.property _ j.property,sub_self]
    exact (Below.zero _).mono fun _ _ p _ _ => (zero p).le
  · intro g k j
    simp only [mixed,atPower_add]
    apply atPower_eq.mpr
    rw [Subgroup.coe_mul,hL.right _ g.property _ k.property _ j.property,sub_self]
    exact (Below.zero _).mono fun _ _ p _ _ => (zero p).le
  · intro s he
    exact ⟨atPower_zero.mpr (hs s he).1,atPower_zero.mpr (hs s he).2⟩

end ScaleLaw

end QINilpotent.PaperI.Scaling
