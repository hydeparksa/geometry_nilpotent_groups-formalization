module

public import QINilpotent.PaperI.EstimateRaw.Words

/-! Exact dyadic scaling. A height J is represented by the single factor
q^J. Clearing denominators of the weights changes the base q, and the same
proof works at every base greater than one. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {Ω : Type*}
    {A : GradedScale e} {q a : ℝ} {hq : 1 < q} {W : Raw L Ω}

def ExactScale (A : GradedScale e) {q : ℝ} (hq : 1 < q) (a : ℝ) (W : Raw L Ω) : Prop :=
  ∀ n j : ℕ, ∀ ω f, W n ω (A.push (pow_pos (zero_lt_one.trans hq) j) f) =
    a^j * W (n+j) ω f

noncomputable def scaled (A : GradedScale e) {q : ℝ} (hq : 1 < q) (a : ℝ)
    (u : Ω → 𝓢(L, ℝ) →L[ℝ] ℝ) : Raw L Ω :=
  fun n ω => (a^n)⁻¹ • (u ω).comp (A.push (pow_pos (zero_lt_one.trans hq) n))

theorem scaled_apply (u : Ω → 𝓢(L, ℝ) →L[ℝ] ℝ) (n : ℕ) (ω : Ω) (f : 𝓢(L, ℝ)) :
    scaled A hq a u n ω f = (a^n)⁻¹ * u ω (A.push (pow_pos (zero_lt_one.trans hq) n) f) :=
  rfl

theorem scaled_exact (A : GradedScale e) {q : ℝ} (hq : 1 < q) {a : ℝ} (ha : 0 < a)
    (u : Ω → 𝓢(L, ℝ) →L[ℝ] ℝ) : ExactScale A hq a (scaled A hq a u) := by
  intro n j ω f
  have eq : A.push (pow_pos (zero_lt_one.trans hq) n)
      (A.push (pow_pos (zero_lt_one.trans hq) j) f) =
      A.push (pow_pos (zero_lt_one.trans hq) (n+j)) f := by
    ext x
    rw [← A.push_mul,A.push_apply,A.push_apply,pow_add]
  rw [scaled_apply,eq,scaled_apply,pow_add a]
  field_simp

/-- Fixed finite order at every individual scale. No integrability of
the random constant is needed. -/
def FixedOrder [MeasurableSpace Ω] (μ : Measure Ω) (W : Raw L Ω) : Prop :=
  ∃ m : ℕ, ∀ᵐ ω ∂μ, ∀ n, ∃ C : ℝ, 0 < C ∧ ∀ f : 𝓢(L, ℝ), ∀ B : ℝ, 0 < B →
    JetBound m B f → |W n ω f| ≤ C * B

def HomogeneousS (A : GradedScale e) (d : ℕ) (P : 𝓢(L, ℝ) →L[ℝ] 𝓢(L, ℝ)) : Prop :=
  ∀ {r : ℝ} (hr : 0 < r) f, P (A.push hr f) = (r^d)⁻¹ • A.push hr (P f)

theorem ExactScale.operator {T : Ω → 𝓢(L, ℝ) →L[ℝ] 𝓢(L, ℝ)} {d : ℕ}
    (h : ExactScale A hq a W) (ht : ∀ ω, HomogeneousS A d (T ω)) :
    ExactScale A hq (a / q^d) (fun n ω => (W n ω).comp (T ω)) := by
  intro n j ω f
  rw [ContinuousLinearMap.comp_apply,ht ω,map_smul,smul_eq_mul,h,
    ContinuousLinearMap.comp_apply,div_pow,div_eq_mul_inv,← pow_mul, Nat.mul_comm, pow_mul]
  ring

theorem ExactScale.word [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c) {ι : Type*} {X : ι → L} {w : ι → ℕ}
    (h : ExactScale A hq a W) (hx : ∀ j r, A.act r (X j) = r^w j • X j) (l : List ι) :
    ExactScale A hq (a / q^degree w l) (pre (rightW C X l) W) :=
  h.operator (T := fun _ => rightW C X l) (fun _ _ hr => rightW_push C A hx l hr)

end QINilpotent.PaperI.Estimates
