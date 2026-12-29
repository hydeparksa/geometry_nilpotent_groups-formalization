module

public import QINilpotent.PaperI.WeightedRay.Moment

/-! Two intrinsic weights can be compared on the same sequence of endpoints. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise

variable {Ω Z : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem samples_subsequence {f : ℕ → ℕ} (h : Tendsto f atTop atTop) :
    Tendsto (fun z : ℕ × Ω => (f z.1,z.2)) (samples μ) (samples μ) := by
  intro B hB
  exact samples_mem.mpr ((samples_mem.mp hB).comp h)

theorem sample_multiples {j : ℕ} (hj : 0 < j) :
    Tendsto (fun z : ℕ × Ω => (z.1 * j,z.2)) (samples μ) (samples μ) := by
  apply samples_subsequence (f := fun n => n * j)
  exact tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right _ hj) tendsto_id

theorem radius_mul (j k : ℕ) : radius (j*k) = (radius j)^k := by
  rw [radius_eq,radius_eq,pow_mul]

def RayReading (μ : Measure Ω) (j : ℕ) (f : ℝ → Ω → Z) (x : Z) :=
  Tendsto (fun z : ℕ × Ω => dy z.1 ^ j • f (radius z.1 ^ j) z.2) (samples μ) (𝓝 x)

variable {j k : ℕ} {f : ℝ → Ω → Z} {x y : Z}

theorem RayReading.multiple (h : RayReading μ j f x) (hk : 0 < k) :
    RayReading μ (k*j) f x := by
  simpa only [RayReading,Function.comp_def,dy,radius_mul,pow_mul,← inv_pow] using!
    (show Tendsto _ _ _ from Tendsto.comp h (sample_multiples hk))

theorem RayReading.unique [IsProbabilityMeasure μ] (h : RayReading μ j f x)
    (l : RayReading μ k f y) (hj : 0 < j) (hk : 0 < k) : x = y := by
  have t := l.multiple hj
  rw [mul_comm] at t
  exact tendsto_nhds_unique (h.multiple hk) t

end QINilpotent.PaperI.Geometry
