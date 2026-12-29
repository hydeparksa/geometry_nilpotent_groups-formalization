module

public import QINilpotent.PaperI.EstimateHeat.Uniform

/-! Integrating the scalar heat estimate against a common random majorant.
The fields of the operator may vary with the sample. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap

namespace Heat
open Operator Scaling
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c)
    (A : GradedScale e)
    [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsAddHaarMeasure ν]
    {q : ℝ} (hq : 1 < q) {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ι κ : Type*} {W : Raw L Ω} {z : Ω → ℝ}

theorem factor (hz : PolyMoments μ z) (b : ℕ) :
    PolyMoments μ (fun ω => (2+|z ω|)^b) := by
  induction b with
  | zero => simpa only [pow_zero] using (PolyMoments.const (μ := μ) (1 : ℝ))
  | succ b ih =>
    simp only [pow_succ]
    exact ih.smul ((PolyMoments.const (2 : ℝ)).add hz.abs)

/-- Apply the specified operator to the test (its formal adjoint on
the random distribution). -/
noncomputable def applied (Y : Ω → κ → L) (P : Operator κ) (W : Raw L Ω) : Raw L Ω :=
  fun n ω => (W n ω).comp (onS C (Y ω) P)

theorem invert_word (D : Dilations G) (hd : 0 < d)
    {X : ι → L} {a : ι → ℕ} (hX : ∀ i r, A.act r (X i) = r^a i • X i)
    {Y : Ω → κ → L} {P : Operator κ}
    (O : ∀ ω, Octave A ν (onS C (Y ω) P) hq)
    (hom : ∀ ω, HomogeneousS A d (onS C (Y ω) P))
    (hz : PolyMoments μ z)
    (hg : Rapid z (fun ω => ((O ω).primitive : L → ℝ)))
    (l : List ι) {β : ℝ} (hβ : 0 ≤ β) (le : q^d * β < 1)
    (scale : ExactScale A hq β (pre (rightW C X l) (applied C Y P W)))
    (v : SchwartzSquare μ (pre (rightW C X l) (applied C Y P W)))
    {m : ℕ} (order : ∀ᵐ ω ∂μ, ∀ n, OrderAt m (W n ω))
    {D₀ : ℝ} (hD : 1 ≤ D₀)
    (growth : ∀ j : ℕ, ∀ {f : 𝓢(L, ℝ)} {B : ℝ}, JetBound m B f →
      JetBound m (D₀^j * B) (A.push (pow_pos (zero_lt_one.trans hq) j) f))
    (lt : D₀ < q^degree a l) :
    RawTested e μ (Square μ) ν 0 (pre (rightW C X l) W) := by
  intro K hK
  obtain ⟨m',B,hB,f⟩ := v
  obtain ⟨b,hb⟩ := sweep_bounds C A ν m' (g := fun ω => (O ω).primitive) hg hK
  have hp := zero_lt_one.trans hq
  have hρ := mul_nonneg (pow_pos hp d).le hβ
  refine ⟨b,_,(square_charge (t := (q^d)⁻¹) hB hρ le).mul (factor hz b),?_⟩
  filter_upwards [order,f,ae_all_iff.mpr (hB.summable hρ le)] with ω ho h sh
  intro n φ hs _ k
  let Z := fun j => pre (rightW C X l) (applied C Y P W) j ω
  have hk : 0 < (2+|z ω|)^b := by positivity
  exact scalar C A ν hq D hd (Z := Z) (n := n) (B := fun j => B j ω) (a := β)
    (Octave.step C A ν hq D (X := X) (O ω) (hom ω) (W n ω) l (asSchwartz φ))
    (O ω).mass hk hβ (fun j => scale n j ω)
    (fun t => h n _ _ hk (hb φ hs k ω t).1)
    (fun j t => h j _ _ hk (hb φ hs k ω t).2) (sh n)
    (tail C A ν hq (ho n) hD growth hX l lt (asSchwartz φ) (O ω).kernel)

end Heat

end QINilpotent.PaperI.Estimates
