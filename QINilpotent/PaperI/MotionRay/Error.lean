module

public import QINilpotent.PaperI.MotionRay.First

/-! Doubling a single flow separates the old displacement from two quadratic terms. -/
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
variable {m w} {L : Type*} [TopologicalSpace G] [NormedAddCommGroup L]
    [NormedSpace ℝ L] {e : ExpChart G L} {X Y : L} {a b : ℝ} {v : U}

noncomputable def defect (m : Motion T D B) (g : G) (ω : Ω) :=
  m.cross g g ω + (1/2 : ℝ) * B (m.f g ω) (m.f g (T.shift g ω))

omit [IsProbabilityMeasure μ] [TopologicalSpace G] in
theorem step (m : Motion T D B) {g : G} (hg : g ∈ D)
    {p : ℝ≥0∞} (hp : 2 ≤ p) (ht : p ≠ ∞) :
    lpNorm (m.k (g*g)) p μ ≤ 2 * lpNorm (m.k g) p μ + lpNorm (m.defect g) p μ := by
  let y := fun ω => m.k g (T.shift g ω)
  have he : m.k (g*g) =ᵐ[μ] m.k g + y + m.defect g := by
    filter_upwards [m.second hg hg] with ω hw
    simp only [hw,y,Pi.add_apply,defect,cross,add_assoc]
  have hw : HasMoments μ y := (m.second_all g).shift (T.mp _)
  have hp' : 1 ≤ p := le_trans (by norm_num) hp
  rw [lp_ae _ he]
  refine (lpNorm_add_le (((m.second_all g).add hw) p ht) hp').trans (add_le_add ?_ le_rfl)
  have hh := lpNorm_add_le (g := y) (m.second_all g p ht) hp'
  rw [show lpNorm y p μ = _ from lp_shift p (m.second_all g) (T.mp g),← two_mul] at hh
  exact hh

namespace Along
variable (u : m.Along e X v) [FiniteDimensional ℝ U]
include u

theorem small_error : FieldCost μ (-2) (fun t => m.defect (e.exp (t⁻¹ • X))) := by
  have hc := RowCost.pair B (u.first_inv.add (u.mark_inv.scale (1/2))) u.mark_inv
  have he := RowCost.pair B u.first_inv (u.first_inv.shift (fun t => T.mp (e.exp (t⁻¹ • X))))
  exact (hc.add (he.scale (1/2))).raise (by norm_num)

end Along
end Motion

end QINilpotent.PaperI.Scaling
