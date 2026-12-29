module

public import QINilpotent.PaperI.AreaTruncation.Transfer

/-! On a doubled letter the derivative of the normalised product has two unweighted terms. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure
open PaperII

variable {G L : Type*} [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G} {S : Action G (Hilbert μ)}
    {X : L} {a s : ℝ} {x y z w : Hilbert μ} {f : G → Hilbert μ}
    {p d q b : ℕ → Hilbert μ}

theorem regular_base (h : Regular (normalised σ s f 0)) : Regular f := by
  have he : normalised σ s f 0 = f := by
    funext g
    simp only [normalised,sample,pow_zero,Real.one_rpow,inv_one,one_smul,Nat.cast_zero,σ.zero]
  rwa [he] at h

theorem Regular.sample (h : Regular f) (σ : DyadicLaw G) (n : ℕ) :
    Regular (Areas.sample σ f n) := h.comp (σ.cont _)

omit [MetricSpace G] in
theorem product_scaled (P : Spatial S) (hx : All x) (hy : All y) (n : ℕ) (g : G) :
    product ((2^n:ℝ)⁻¹ • x) (S.T g ((2^n:ℝ) • y)) = product x (S.T g y) := by
  rw [map_smul,product_weights hx (P.all g hy)]

theorem normalised_times (σ : DyadicLaw G) (P : Spatial S) (hf : ∀ g, All (f g)) (hy : All y)
    (n : ℕ) (g : G) :
    product (normalised σ 1 f n g) (shifted σ S ((2^n:ℝ) • y) n g) =
      product (sample σ f n g) (shifted σ S y n g) := by
  rw [normalised,Real.rpow_one]
  exact product_scaled P (hf _) hy _ _

theorem Letter.window_product [IsProbabilityMeasure μ] [IsTopologicalGroup G]
    (I : Letter e σ S X 2) (hf : ∀ g, All (f g)) (h : Velocity e S X f x)
    (hx : All x) (k : ReturnWindow e S X 2 1 y q b) (n : ℕ) (g : G) :
    HasDerivAt (fun t : ℝ => product (normalised σ 1 f n (g * e.exp (t • X)))
      (shifted σ S (lower q n) n (g * e.exp (t • X))))
      (shifted σ S (product (q n) x) n g +
        product (sample σ f n g) (shifted σ S (b n) n g)) 0 := by
  have hh := (I.product_derivative hf h (k.derivative n) hx (k.all n) (k.diff n) n g).const_smul
    (((2^n:ℝ)^2)⁻¹)
  have he (t : G) :
      product (normalised σ 1 f n t) (shifted σ S (lower q n) n t) =
        ((2^n:ℝ)^2)⁻¹ • product (sample σ f n t) (shifted σ S (q n) n t) := by
    rw [normalised,Real.rpow_one,lower,shifted,map_smul,shifted]
    exact product_lower (hf _) (I.spatial.all _ (k.all n)) n
  simp_rw [he]
  rw [Real.rpow_two,inv_smul_smul₀ (by positivity : (2^n:ℝ)^2 ≠ 0)] at hh
  rw [shifted,spatial_product I.spatial (k.all n) hx,product_comm _ (S.T _ x)]
  exact hh

end QINilpotent.PaperI.Areas
