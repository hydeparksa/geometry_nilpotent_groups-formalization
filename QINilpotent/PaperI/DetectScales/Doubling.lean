module

public import QINilpotent.PaperI.DetectScales.Moment

/-! Dyadic differences are measured at the shorter of the two radii for summation from infinity. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : ℝ → Ω → ℝ} {P : ℕ → ℝ → Ω → Prop} {B C h : ℝ}

def ChordSmall (μ : Measure Ω) (g : ℝ → Ω → ℝ) :=
  Below 1 (fun r p => lpNorm (fun ω => 2 * g r ω - g (2*r) ω) p μ)

theorem GoodSets.chord_small [IsProbabilityMeasure μ] (A : GoodSets μ P)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hh : 0 < h)
    (all : ∀ l, 0 ≤ l → ∀ ω, |g l ω| ≤ B * l)
    (good : ∀ᶠ l : ℝ in atTop, ∀ ω ∈ A.good (height l),
      |2 * g (l/2) ω - g l ω| ≤ C * l^(1-h)) : ChordSmall μ g := by
  have b (l : ℝ) (hl : 1 ≤ l) (ω : Ω) : |2 * g (l/2) ω - g l ω| ≤ 2*B*l := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [all (l/2) (by linarith) ω,all l (by linarith) ω]
  obtain ⟨a,ha,K,hK,est⟩ := A.moment (g := fun r ω => 2 * g (r/2) ω - g r ω)
    (by positivity : 0 ≤ 2*B) hC hh b good
  refine ⟨a,ha,_,hK.scale (by positivity : 0 ≤ (2:ℝ)^a),fun r hr p hp ht => ?_⟩
  have t := est (2*r) (by linarith) p hp ht
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by linarith : 0 ≤ r),← mul_assoc,
    mul_comm (K p)] at t
  simp only [show 2*r/2 = r by ring] at t
  exact t

variable {G L V : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {u : Ω → G → V}

omit [MeasurableSpace Ω] in
theorem UniformFirst.ray_bound (reg : UniformFirst e u) (l : Dual ℝ V) (x : L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 ≤ t → ∀ ω, |l (u ω (e.exp (t • x)))| ≤ B * t := by
  obtain ⟨C,hC,h⟩ := reg.modulus
  let k := l.toContinuousLinearMap
  refine ⟨‖k‖ * C * ‖x‖,by positivity,fun t ht ω => ?_⟩
  have b := h ω 1 (e.exp (t • x))
  rw [reg.one,dist_zero_left,inv_one,one_mul,e.exp.symm_apply_apply,norm_smul,
    Real.norm_of_nonneg ht] at b
  rw [← Real.norm_eq_abs]
  exact (k.le_opNorm _).trans ((mul_le_mul_of_nonneg_left b (norm_nonneg k)).trans_eq (by ring))

end QINilpotent.PaperI.Geometry
