module

public import QINilpotent.PaperI.SecondMotion.Scales

/-! The first-layer bounds are closed under products and inverses at every scale. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G U : Type*} [Group G] [AddCommGroup U] [Module ℝ U]
    {S : Action G (Hilbert μ)} {T : Spatial S} {D : Subgroup G} {B : U →ₗ[ℝ] Dual ℝ U}
namespace Motion
variable (m : Motion T D B) {g j k : ℝ → G}
    (hg : ∀ r, g r ∈ D) (hj : ∀ r, j r ∈ D) (hk : ∀ r, k r ∈ D)
variable (w : TwoScales B)
variable {m w} (u : m.Controlled w g) (v : m.Controlled w j)

omit [IsProbabilityMeasure μ]

theorem Controlled.one : m.Controlled w 1 := by
  have ha (r : ℝ) : m.a ((1 : ℝ → G) r) = 0 := m.mark_one
  have hf (r : ℝ) : m.f ((1 : ℝ → G) r) =ᵐ[μ] fun _ => 0 := m.first_one
  refine ⟨fun _ => D.one_mem,?_,?_,?_,?_,?_⟩
  · exact .within fun r _ => by rw [ha]; exact Submodule.zero_mem _
  · exact .within fun r _ => by rw [ha]; exact Submodule.zero_mem _
  all_goals exact ModCost.congr (ModCost.within fun _ _ => Submodule.zero_mem _) (fun r => (hf r).symm)

include u

include v in
theorem Controlled.mul : m.Controlled w (g*j) := by
  have ha (r : ℝ) : (fun _ : Ω => m.a (g r) + m.a (j r)) =ᵐ[μ] fun _ => m.a ((g*j) r) :=
    Eventually.of_forall fun _ => (m.mark (u.mem r) (v.mem r)).symm
  have hf (r : ℝ) : (fun ω => m.f (g r) ω + m.f (j r) (T.shift (g r) ω)) =ᵐ[μ]
      m.f ((g*j) r) := EventuallyEq.symm (m.first (u.mem r) (v.mem r))
  have hs := fun r => T.mp (g r)
  exact ⟨fun r => D.mul_mem (u.mem r) (v.mem r),(u.mark.add v.mark).congr ha,
    (u.short.add v.short).congr ha,(u.raw.add (v.raw.shift hs)).congr hf,
    (u.off.add (v.off.shift hs)).congr hf,(u.low.add (v.low.shift hs)).congr hf⟩

theorem Controlled.inv : m.Controlled w g⁻¹ := by
  have h (r : ℝ) : (g⁻¹) r ∈ D := D.inv_mem (u.mem r)
  have ha (r : ℝ) : (fun _ : Ω => -m.a (g r)) =ᵐ[μ] fun _ => m.a ((g⁻¹) r) := by
    have hh := m.mark (h r) (u.mem r)
    rw [Pi.inv_apply,inv_mul_cancel,m.mark_one,eq_comm,add_eq_zero_iff_eq_neg] at hh
    exact Eventually.of_forall fun _ => hh.symm
  have hf (r : ℝ) : (fun ω => -m.f (g r) (T.shift ((g⁻¹) r) ω)) =ᵐ[μ] m.f ((g⁻¹) r) := by
    have hh := m.first (h r) (u.mem r)
    rw [Pi.inv_apply,inv_mul_cancel] at hh
    filter_upwards [hh,m.first_one] with ω hr he
    rw [he,eq_comm,add_eq_zero_iff_eq_neg] at hr
    exact hr.symm
  have hs := fun r => T.mp ((g⁻¹) r)
  exact ⟨h,u.mark.neg.congr ha,u.short.neg.congr ha,(u.raw.shift hs).neg.congr hf,
    (u.off.shift hs).neg.congr hf,(u.low.shift hs).neg.congr hf⟩

end Motion

end QINilpotent.PaperI.Scaling
