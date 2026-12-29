module

public import QINilpotent.PaperI.ScaleWord.Boxes

/-! All finite moments. The estimates below only involve finite exponents. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {f g : Ω → E} {h : Ω → F} {p : ℝ≥0∞}

def HasMoments (μ : Measure Ω) (f : Ω → E) := ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp f p μ

theorem twice (p : ℝ≥0∞) : (2*p).HolderTriple (2*p) p := by
  constructor
  rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp)),← two_mul,
    ← mul_assoc,ENNReal.mul_inv_cancel (by norm_num) (by simp),one_mul]

theorem finite_twice (hp : p ≠ ∞) : 2*p ≠ ∞ := ENNReal.mul_ne_top (by simp) hp

theorem HasMoments.meas (m : HasMoments μ f) : AEStronglyMeasurable f μ :=
  (m 1 (by simp)).aestronglyMeasurable

theorem HasMoments.congr (m : HasMoments μ f) (eq : f =ᵐ[μ] g) : HasMoments μ g :=
  fun p hp => (memLp_congr_ae eq).mp (m p hp)

theorem HasMoments.add (a : HasMoments μ f) (b : HasMoments μ g) :
    HasMoments μ (fun ω => f ω + g ω) := fun p hp => (a p hp).add (b p hp)

theorem HasMoments.sub (a : HasMoments μ f) (b : HasMoments μ g) :
    HasMoments μ (fun ω => f ω - g ω) := fun p hp => (a p hp).sub (b p hp)

theorem HasMoments.const [IsFiniteMeasure μ] (x : E) :
    HasMoments μ (fun _ => x) := fun _ _ => memLp_const _

variable [NormedSpace ℝ E] {r : Ω → ℝ}

theorem HasMoments.smul (a : HasMoments μ r) (b : HasMoments μ f) :
    HasMoments μ (fun ω => r ω • f ω) := by
  intro p hp
  have := twice p
  exact (a _ (finite_twice hp)).smul (b _ (finite_twice hp))

theorem lp_smul (a : HasMoments μ r) (b : HasMoments μ f) (hp : p ≠ ∞) :
    lpNorm (fun ω => r ω • f ω) p μ ≤ lpNorm r (2*p) μ * lpNorm f (2*p) μ := by
  have := twice p
  have hh := eLpNorm_smul_le_mul_eLpNorm (p := 2*p) (q := 2*p) (r := p) a.meas b.meas
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (a _ (finite_twice hp)).eLpNorm_ne_top (b _ (finite_twice hp)).eLpNorm_ne_top) hh
  rw [ENNReal.toReal_mul] at he
  exact he

end QINilpotent.PaperI.Scaling
