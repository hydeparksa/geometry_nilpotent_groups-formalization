module

public import QINilpotent.PaperI.ScaleMoments.Limit

/-! Moment limits determine the norms and are unique. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {Ω E F I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {f g : I → Ω → E} {h : I → Ω → F}
    {l : Filter I} {m : Filter J} {a b : E} {d : F} {p : ℝ≥0∞}
variable [IsProbabilityMeasure μ]

namespace MomentLimit

omit [IsProbabilityMeasure μ] in
theorem compare {u v : Ω → E} (hu : HasMoments μ u) (hv : HasMoments μ v)
    (hp : 1 ≤ p) (ht : p ≠ ∞) :
    |lpNorm u p μ - lpNorm v p μ| ≤ lpNorm (fun ω => u ω - v ω) p μ := by
  let w := fun ω => u ω - v ω
  have he : w + v = u := funext fun _ => sub_add_cancel _ _
  have hh : u - w = v := funext fun _ => sub_sub_cancel _ _
  have hw : HasMoments μ w := hu.sub hv
  have x := lpNorm_add_le (g := v) (hw p ht) hp
  have y := lpNorm_sub_le (g := w) (hu p ht) hp
  rw [he] at x
  rw [hh] at y
  change _ ≤ lpNorm w p μ
  rw [abs_le]
  constructor <;> linarith

theorem norm (s : MomentLimit μ l f a) (hp : 1 ≤ p) (ht : p ≠ ∞) :
    Tendsto (fun i => lpNorm (f i) p μ) l (𝓝 ‖a‖) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ (s.dist p hp ht)
  filter_upwards [s.mem] with i hi
  rw [Real.norm_eq_abs,← lp_const (μ := μ) hp a]
  exact compare hi (.const a) hp ht

theorem unique [l.NeBot] (s : MomentLimit μ l f a) (t : MomentLimit μ l f b) : a = b := by
  have ha := s.dist 1 le_rfl (by simp)
  have hb := t.dist 1 le_rfl (by simp)
  have hl : Tendsto (fun _ : I => ‖a-b‖) l (𝓝 0) := by
    have ht := hb.add ha
    rw [add_zero] at ht
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ht
    filter_upwards [s.mem] with i hi
    have hh := lpNorm_sub_le (g := fun ω => f i ω - a) ((hi.sub (.const b)) 1 (by simp)) le_rfl
    rw [show (fun ω => f i ω - b) - (fun ω => f i ω - a) = (fun _ => a-b) by
      ext; simp only [Pi.sub_apply]; abel,lp_const le_rfl] at hh
    exact hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hl))

end MomentLimit

end QINilpotent.PaperI.Scaling
