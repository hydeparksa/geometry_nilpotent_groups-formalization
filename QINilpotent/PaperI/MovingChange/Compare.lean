module

public import QINilpotent.PaperI.MovingChange.Data

/-! Paper I §18. Two smoothings at uniformly bounded distance have the same
asymptotic horizontal errors on long rays. No regularity of the two sequences
is necessary. The estimates use the additive first projection on the target. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving.Samples
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric Measure Hull
open scoped NNReal ContDiff

universe u
variable {G H : Type*} [Group G] [MetricSpace G] [Group H] [MetricSpace H]
    {L : Type u} {M : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M}
    {Ω Ω' : Type u} [TopologicalSpace Ω] [TopologicalSpace Ω']
    {T : Motion G Ω} {T' : Motion G Ω'}
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    {c m : ℕ} {C : CentralFiltration e c} {D : CentralFiltration d m}
    {P : Split C} (Q : Split D)
    (F : Samples T e d) (F' : Samples T' e d)

private noncomputable def abelian (a : H) : M := Q.pr 0 (d.exp.symm a)

variable [FiniteDimensional ℝ M]

private theorem abelian_sub (a b : H) :
    abelian Q (a⁻¹*b) = abelian Q b - abelian Q a :=
  congrArg Subtype.val (first_difference Q a b)

omit [IsTopologicalGroup G] [IsTopologicalGroup H] [FiniteDimensional ℝ M] in
private theorem shifted {U : G → H} {w : Ω} (h : F.map w = rebased U 1) (g k : G) :
    F.map (T.act g w) k = rebased U g k := by
  apply mul_left_cancel (a := F.map w g)
  rw [← F.cocycle,h]
  simp only [rebased,one_mul,mul_assoc,mul_inv_cancel_left]

variable [IsIsometricSMul H H]

private theorem uniform (v : Subdivision H) (J : ℝ) :
    ∃ B : ℝ, ∀ {a b : H}, dist a b ≤ J → ‖abelian Q a - abelian Q b‖ ≤ B := by
  have : LocallyCompactSpace H := d.exp.symm.isClosedEmbedding.locallyCompactSpace
  have ct : Continuous (abelian Q) :=
    (Q.pr 0).continuous_of_finiteDimensional.comp d.exp.symm.continuous
  obtain ⟨B,hB⟩ := (v.compact J).exists_bound_of_continuousOn ct.continuousOn
  refine ⟨B,fun {a b} h => ?_⟩
  rw [← abelian_sub]
  apply hB
  rwa [Metric.mem_closedBall,← dist_mul_left b,mul_inv_cancel_left,mul_one]

omit [IsIsometricSMul H H] [IsTopologicalGroup G] in
private theorem pointwise {U V : G → H} {w : Ω} {w' : Ω'}
    (h : F.map w = rebased U 1) (k : F'.map w' = rebased V 1)
    {B : ℝ} (b : ∀ g, ‖abelian Q (U g) - abelian Q (V g)‖ ≤ B)
    (x : L) (y : M) (n : ℕ) (g : G) :
    ‖F.error Q x y n (T.act g w) - F'.error Q x y n (T'.act g w')‖ ≤ dy n * (B+B) := by
  rw [Real.norm_eq_abs]
  refine (abs_norm_sub_norm_le (F.slope Q x n (T.act g w) - y)
    (F'.slope Q x n (T'.act g w') - y)).trans ?_
  let t := Cocycle.atRay e n x
  rw [sub_sub_sub_cancel_right]
  change ‖dy n • abelian Q (F.map (T.act g w) t) -
    dy n • abelian Q (F'.map (T'.act g w') t)‖ ≤ _
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (dy_pos n).le,shifted F h,shifted F' k,
    rebased,rebased,abelian_sub,abelian_sub,sub_sub_sub_comm]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (b _) (b _))) (dy_pos n).le

variable [MeasurableSpace L] [BorelSpace L] {η : Measure L} [IsAddHaarMeasure η]
    {φ : L → ℝ}

omit [NormedSpace ℝ L] in
private theorem weighted_bound (ct : Continuous φ) (co : HasCompactSupport φ)
    (nn : 0 ≤ φ) (mass : (∫ y, φ y ∂η) = 1)
    {f g : L → ℝ} (hc : Continuous f) (hd : Continuous g)
    {A : ℝ} (h : ∀ t, ‖f t - g t‖ ≤ A) :
    ‖(∫ t, φ t * f t ∂η) - ∫ t, φ t * g t ∂η‖ ≤ A := by
  have int {k : L → ℝ} (hk : Continuous k) : Integrable (fun t => φ t * k t) η :=
    (ct.mul hk).integrable_of_hasCompactSupport (co.mul_right (f' := k))
  rw [← integral_sub (int hc) (int hd)]
  have he : (∫ t, φ t * A ∂η) = A := by rw [integral_mul_const,mass,one_mul]
  refine le_trans (norm_integral_le_of_norm_le (int (continuous_const (y := A))) ?_) he.le
  exact ae_of_all _ fun t => by
    rw [← mul_sub,norm_mul,Real.norm_of_nonneg (nn t)]
    exact mul_le_mul_of_nonneg_left (h t) (nn t)

variable [FiniteDimensional ℝ L] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {R : ℕ → ℝ} {ξ : ℕ → Ω} {ζ : ℕ → Ω'} {μ : ProbabilityMeasure Ω}
    {ν : ProbabilityMeasure Ω'} {U V : ℕ → G → H} {J : ℝ}

/-- If two sequences of maps differ by a bounded amount, probing their
limiting laws along a long ray gives the same mean error up to a term
tending to zero. The laws need only be limits along the same radii, with
the same averaging density. -/
theorem compare (v : Subdivision H) (sm : ContDiff ℝ ∞ φ) (co : HasCompactSupport φ)
    (nn : 0 ≤ φ) (mass : (∫ y, φ y ∂η) = 1)
    (a : ScaledLimit T η φ P R ξ μ) (b : ScaledLimit T' η φ P R ζ ν)
    (close : ∀ i g, dist (U i g) (V i g) ≤ J)
    (left : ∀ i, F.map (ξ i) = rebased (U i) 1)
    (right : ∀ i, F'.map (ζ i) = rebased (V i) 1) (x : L) (y : M) :
    Tendsto (fun n => (∫ z, F.error Q x y n z ∂(μ : Measure Ω)) -
      (∫ z, F'.error Q x y n z ∂(ν : Measure Ω'))) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := uniform Q v J
  refine squeeze_zero_norm (a := fun n => dy n * (B+B)) (fun n => ?_)
    (by simpa only [zero_mul] using dy_small.mul_const (B+B))
  apply le_of_tendsto ((a (F.error Q x y n)).sub (b (F'.error Q x y n))).norm
  refine Eventually.of_forall fun i => ?_
  have h := e.exp.continuous.comp (P.dil (R i)).continuous_of_finiteDimensional
  exact weighted_bound sm.continuous co nn mass
    ((F.error Q x y n).continuous.comp ((T.orbit (ξ i)).comp h))
    ((F'.error Q x y n).continuous.comp ((T'.orbit (ζ i)).comp h))
    (fun t => pointwise Q F F' (left i) (right i) (fun g => hB (close i g))
      x y n (e.exp (P.dil (R i) t)))

end QINilpotent.PaperI.Moving.Samples
