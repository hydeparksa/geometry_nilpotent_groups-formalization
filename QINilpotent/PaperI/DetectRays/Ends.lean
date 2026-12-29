module

public import QINilpotent.PaperI.DetectScales.LeastChord
public import QINilpotent.PaperI.CommutatorPower.First

/-! The second difference removes the marking and leaves four stationary terms counted with multiplicity. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric
open Cuts PaperII.Weak

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g k : ℝ → Ω → ℝ} {a : ℝ} {z : Ω → ℝ} {σ : ℝ → Ω → Ω}

theorem ChordSmall.correct (h : ChordSmall μ g) (hz : PolyMoments μ z)
    (mp : ∀ t, MeasurePreserving (σ t) μ μ)
    (eq : ∀ t, k t =ᵐ[μ] fun ω => g t ω + z (σ t ω) - z ω - t*a) :
    ChordSmall μ k := by
  let K (p : ℝ≥0∞) := lpNorm z p μ
  have hk : Allowance K := ⟨fun _ => lpNorm_nonneg,hz.cost⟩
  have small : Below 1 (fun _ p => 4 * K p) :=
    ⟨0,zero_lt_one,_,hk.scale (by norm_num : (0:ℝ) ≤ 4),fun _ _ _ _ _ => by simp⟩
  unfold ChordSmall at *
  apply (h.add small).mono
  intro r _ p hp ht
  have hp' : 1 ≤ p := le_trans (by norm_num) hp
  let u := fun ω => z (σ r ω)
  let v := fun ω => z (σ (2*r) ω)
  let w := (u-v) + (u-z)
  have hu : MemLp u p μ := hz.all.shift (mp r) p ht
  have hv : MemLp v p μ := hz.all.shift (mp (2*r)) p ht
  have hh : MemLp w p μ := (hu.sub hv).add (hu.sub (hz.all p ht))
  have ew : (fun ω => 2 * k r ω - k (2*r) ω) =ᵐ[μ]
      (fun ω => 2 * g r ω - g (2*r) ω) + w := by
    filter_upwards [eq r,eq (2*r)] with ω he hf
    simp only [he,hf,w,u,v,Pi.add_apply,Pi.sub_apply]
    ring
  rw [lp_ae _ ew]
  refine (lpNorm_add_le' hh hp').trans (add_le_add le_rfl ?_)
  have eu : lpNorm u p μ = K p := lp_shift p hz.all (mp r)
  have ev : lpNorm v p μ = K p := lp_shift p hz.all (mp (2*r))
  refine (lpNorm_add_le (hu.sub hv) hp').trans
    ((add_le_add (lpNorm_sub_le hu hp') (lpNorm_sub_le hu hp')).trans ?_)
  rw [eu,ev]
  change K p + K p + (K p + K p) ≤ 4 * K p
  linarith

end QINilpotent.PaperI.Geometry
