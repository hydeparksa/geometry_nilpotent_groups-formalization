module

public import QINilpotent.PaperI.EstimateField.Schwartz

/-! Conjugation of invariant derivatives by a group homomorphism in
exponential coordinates. A pushforward of densities has the reciprocal
weight. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff SchwartzMap

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c)

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
def PreservesLaw (e : ExpChart G L) (B : L →L[ℝ] L) : Prop :=
  ∀ x y, B (e.product (x,y)) = e.product (B x,B y)

variable {B : L →L[ℝ] L} {f g : 𝓢(L, ℝ)} {a : ℝ}

theorem leftS_natural (h : PreservesLaw e B) (eq : ∀ x, f x = a * g (B x)) (v x : L) :
    leftS C v f x = a * leftS C (B v) g (B x) := by
  apply (leftS_at C v f x).unique
  simp only [eq,h _ _,map_smul]
  exact (leftS_at C (B v) g (B x)).const_mul a

theorem rightS_natural (h : PreservesLaw e B) (eq : ∀ x, f x = a * g (B x)) (v x : L) :
    rightS C v f x = a * rightS C (B v) g (B x) := by
  apply (rightS_at C v f x).unique
  simp only [eq,h _ _,map_neg,map_smul]
  exact (rightS_at C (B v) g (B x)).const_mul a

theorem rightS_smul (v : L) (t : ℝ) (f : 𝓢(L, ℝ)) :
    rightS C (t • v) f = t • rightS C v f := by
  simp only [rightS, ContinuousLinearMap.comp_apply, leftS_smul, map_smul]

variable (A : GradedScale e) {r : ℝ} {j : ℕ} {v : L}

theorem leftS_push (hr : 0 < r) (hv : ∀ t, A.act t v = t^j • v) (f : 𝓢(L, ℝ)) :
    leftS C v (A.push hr f) = (r^j)⁻¹ • A.push hr (leftS C v f) := by
  ext x
  have law : PreservesLaw e (A.act r⁻¹) := A.product _
  rw [leftS_natural C law (A.push_apply hr f) v x, hv, leftS_smul, inv_pow]
  change _ * ((r^j)⁻¹ * leftS C v f _) = (r^j)⁻¹ * A.push hr (leftS C v f) x
  rw [A.push_apply,mul_left_comm]

theorem rightS_push (hr : 0 < r) (hv : ∀ t, A.act t v = t^j • v) (f : 𝓢(L, ℝ)) :
    rightS C v (A.push hr f) = (r^j)⁻¹ • A.push hr (rightS C v f) := by
  ext x
  have law : PreservesLaw e (A.act r⁻¹) := A.product _
  rw [rightS_natural C law (A.push_apply hr f) v x,hv,rightS_smul,inv_pow]
  change _ * ((r^j)⁻¹ * rightS C v f _) = (r^j)⁻¹ * A.push hr (rightS C v f) x
  rw [A.push_apply,mul_left_comm]

end QINilpotent.PaperI.Estimates
