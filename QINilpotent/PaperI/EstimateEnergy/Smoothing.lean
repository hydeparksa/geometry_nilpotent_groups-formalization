module

public import QINilpotent.PaperI.EstimateConvolution.Sweep

/-! Smoothing a distribution on the left preserves the equations in the
left invariant generators. Uniform Schwartz bounds for the translated
test will control the growth of the local norm under dilation. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Heat.Energy
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff SchwartzMap

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c)

include C in
theorem rapid_window (x : L) (K : 𝓢(L,ℝ)) :
    Rapid (fun _ : Unit => 0) (fun _ z => K (e.product (x,-z))) := by
  have k := Integration.product C
  have g : PolynomialMap (fun z => e.product (x,-z)) :=
    k.comp ((PolynomialMap.const x).pair PolynomialMap.identity.neg)
  have a : PolynomialMap (fun z => e.product (-z,x)) :=
    k.comp (PolynomialMap.identity.neg.pair (PolynomialMap.const x))
  exact (Rapid.unit K).change (polynomial_temperate g) (polynomial_temperate a)
    (prod_flip e x)

/-- A test for the convolution at the coordinate `x`. -/
noncomputable def window (K : 𝓢(L,ℝ)) (x : L) : 𝓢(L,ℝ) :=
  (rapid_window C x K).schwartz ()

theorem window_apply (K : 𝓢(L,ℝ)) (x z : L) :
    window C K x z = K (e.product (x,-z)) := rfl

/-- Left convolution with a real tempered distribution. -/
noncomputable def leftSmooth (K : 𝓢(L,ℝ)) (W : 𝓢(L,ℝ) →L[ℝ] ℝ) (x : L) : ℝ :=
  W (window C K x)

include C in
theorem rapid_cut {I : Type*} {f : I → L → ℝ} (hf : Rapid (fun _ => 0) f)
    (χ : L → ℝ) (hc : HasCompactSupport χ) (hs : ContDiff ℝ ∞ χ) :
    Rapid (fun _ => 0) (fun i (p : L × L) => χ p.1 * f i (e.product (p.1,-p.2))) := by
  have x := PolynomialMap.linear (LinearMap.fst ℝ L L)
  have z := PolynomialMap.linear (LinearMap.snd ℝ L L)
  have k := Integration.product C
  have a := x.pair (k.comp (x.pair z.neg))
  have b := x.pair (k.comp (z.neg.pair x))
  exact ((Rapid.compact _ hc hs).tensor hf).change
    (polynomial_temperate a) (polynomial_temperate b)
    (fun p => Prod.ext rfl (prod_flip e p.1 p.2))

theorem window_continuous (K : 𝓢(L,ℝ)) : Continuous (window C K) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let χ : ContDiffBump x := ⟨1,2,zero_lt_one,by norm_num⟩
  let F := (rapid_cut C (Rapid.unit K) χ χ.hasCompactSupport χ.contDiff).schwartz ()
  apply (slice_continuous F).continuousAt.congr
  filter_upwards [closedBall_mem_nhds x zero_lt_one] with y hy
  ext z
  change χ y * K (e.product (y,-z)) = K _
  rw [χ.one_of_mem_closedBall hy,one_mul]

theorem leftSmooth_continuous (K : 𝓢(L,ℝ)) (W : 𝓢(L,ℝ) →L[ℝ] ℝ) :
    Continuous (leftSmooth C K W) :=
  W.continuous.comp (window_continuous C K)

/-- The derivative order needed to control the smoothing depends on the
distribution order, independently of any moment constraints on the tests. -/
theorem window_bound (m : ℕ) :
    ∃ b : ℕ, ∀ φ : Kernel e, Supported (closedBall 0 1) φ → SmallTest b 1 φ →
      ∀ x ∈ closedBall (0 : L) 1, JetBound m (2^b) (window C (asSchwartz φ) x) := by
  let T := closedBall (0 : L) 1
  let F (x : T) (φ : Kernel e) (z : L) := value φ (e.product (x.val,-z))
  obtain ⟨b,hb⟩ := uniform_test (fun _ : T => 0) F (isCompact_closedBall _ _) m
    (fun x s h => by
      have hh := (rapid_cut C h (cutoff L) (cutoff L).hasCompactSupport
        (cutoff L).contDiff).slice (fun j => (x j).val)
      have eq (j : ℕ) : cutoff L (x j).val = 1 :=
        (cutoff L).one_of_mem_closedBall (x j).property
      simpa only [eq,one_mul] using hh)
  refine ⟨b,fun φ hs ht x hx => ?_⟩
  have t := hb ⟨x,hx⟩ φ hs ht
  rw [abs_zero,add_zero] at t
  exact t

variable (A : GradedScale e)

theorem window_push {r : ℝ} (hr : 0 < r) (K : 𝓢(L,ℝ)) (x : L) :
    A.push hr (window C (A.push (inv_pos.mpr hr) K) (A.act r⁻¹ x)) = window C K x := by
  ext z
  rw [A.push_apply,window_apply,A.push_apply,window_apply,inv_inv,
    ← map_neg,← A.product,A.inverse hr.ne',inv_pow,inv_inv,
    ← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hr.ne'),one_mul]

theorem leftSmooth_scale {Ω : Type*} {q α : ℝ} {hq : 1 < q} {W : Raw L Ω}
    (h : ExactScale A hq α W) (n j : ℕ) (o : Ω) (K : 𝓢(L,ℝ)) (x : L) :
    leftSmooth C K (W n o) x =
      α^j * leftSmooth C (A.push (inv_pos.mpr (pow_pos (zero_lt_one.trans hq) j)) K)
        (W (n+j) o) (A.act (q^j)⁻¹ x) := by
  unfold leftSmooth
  rw [← h n j o,window_push C A]

end QINilpotent.PaperI.Estimates.Heat.Energy
