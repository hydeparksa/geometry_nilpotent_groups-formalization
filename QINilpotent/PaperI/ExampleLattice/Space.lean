module

public import QINilpotent.PaperI.ExampleLaw.System
public import Mathlib.Topology.Algebra.ProperAction.Basic

/-! The compact integer Heisenberg quotient. We use inversion to present the right translation space as a quotient by right multiplication. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Lattice
open Module Set Filter Topology
open Heis Paths MeasureTheory Cuts Mark Real
open scoped RealInnerProductSpace ENNReal NNReal

noncomputable def Γ : Subgroup H where
  carrier := {g | g.x ∈ range ((↑) : ℤ → ℝ) ∧ g.y ∈ range ((↑) : ℤ → ℝ) ∧
                   g.z ∈ range ((↑) : ℤ → ℝ)}
  one_mem' := ⟨⟨0,by simp⟩,⟨0,by simp⟩,⟨0,by simp⟩⟩
  mul_mem' := by
    rintro g h ⟨⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩⟩ ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩
    exact ⟨⟨i+a,by simp [hi,ha]⟩,⟨j+b,by simp [hj,hb]⟩,⟨k+c-j*a,by simp [hj,ha,hk,hc]⟩⟩
  inv_mem' := by
    rintro g ⟨⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩⟩
    exact ⟨⟨-i,by simp [hi]⟩,⟨-j,by simp [hj]⟩,⟨-k-j*i,by simp [hi,hj,hk]⟩⟩

instance closed : IsClosed (Γ : Set H) := by
  have h := Int.isClosedEmbedding_coe_real.isClosed_range
  exact (h.preimage H.continuous_x).inter ((h.preimage H.continuous_y).inter
    (h.preimage H.continuous_z))

abbrev Space := H ⧸ Γ

noncomputable def proj (g : H) : Space := QuotientGroup.mk g⁻¹
noncomputable def rep (s : Space) := (Quotient.out s)⁻¹

theorem onto : IsQuotientMap proj :=
  (QuotientGroup.isQuotientMap_mk Γ).comp (Homeomorph.inv H).isQuotientMap

@[simp] theorem proj_rep (s : Space) : proj (rep s) = s := by
  rw [proj,rep,inv_inv]
  exact QuotientGroup.out_eq' s

theorem coset {g h : H} : proj g = proj h ↔ g * h⁻¹ ∈ Γ := by
  rw [proj,proj,QuotientGroup.eq,inv_inv]

theorem invariant {a : H} (ha : a ∈ Γ) (g : H) : proj (a*g) = proj g := by
  rw [coset,mul_inv_cancel_right]
  exact ha

instance compact : CompactSpace Space := by
  let B := Icc (0:ℝ) 1
  let cube := (B ×ˢ B) ×ˢ B
  have hc : IsCompact cube := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have he : (proj ∘ H.coord.symm) '' cube = univ := by
    refine eq_univ_of_forall (fun s => ?_)
    let g := rep s
    let a : H := ⟨-⌊g.x⌋,-⌊g.y⌋,-⌊g.z+⌊g.y⌋*g.x⌋⟩
    have ha : a ∈ Γ := ⟨⟨-⌊g.x⌋,by simp [a]⟩,⟨-⌊g.y⌋,by simp [a]⟩,
      ⟨-⌊g.z+⌊g.y⌋*g.x⌋,by simp [a]⟩⟩
    have hf (x : ℝ) : -↑⌊x⌋ + x ∈ B := by
      rw [← sub_eq_neg_add]
      exact ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
    refine ⟨H.coord (a*g),⟨⟨hf _,hf _⟩,?_⟩,?_⟩
    · change -↑⌊g.z+⌊g.y⌋*g.x⌋ + g.z - -↑⌊g.y⌋ * g.x ∈ B
      rw [neg_mul,sub_neg_eq_add,add_assoc]
      exact hf _
    rw [Function.comp_apply,Equiv.symm_apply_apply,invariant ha]
    exact proj_rep _
  rw [← isCompact_univ_iff,← he]
  exact hc.image (onto.continuous.comp H.chart.symm.continuous)

end QINilpotent.PaperI.Examples.Lattice
