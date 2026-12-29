module

public import QINilpotent.PaperI.AreaWindow.Fourth
public import QINilpotent.PaperI.AreaWindow.Alternatives

/-! Differentiating two stationary factors along a physical letter. -/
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

variable [IsProbabilityMeasure μ] (P : Spatial S) (hs : S.Strong)
include P hs

theorem orbit_regular (hx : All x) : Regular (fun g => S.T g x) :=
  .of_continuous (hs x) fun _ => ⟨fun p => size p x, Eventually.of_forall
    fun _ => ⟨P.all _ hx,fun p _ _ => (P.size_eq _ _ p).le⟩⟩

theorem HasLine.product [IsTopologicalGroup G] (h : HasLine e S X x y) (k : HasLine e S X z w)
    (hx : All x) (hy : All y) (hz : All z) (hw : All w) :
    HasLine e S X (Areas.product x z) (Areas.product y z + Areas.product x w) := by
  have hh := line_product (u := fun g => S.T g x) (v := fun g => S.T g z)
    (fun g => P.all g hx) (fun g => P.all g hz) (orbit_regular P hs hy) (orbit_regular P hs hw)
    h.velocity k.velocity 1
  simpa only [one_mul,S.one,HasLine,spatial_product P hx hz] using! hh

omit P hs in
theorem Letter.product_derivative [IsTopologicalGroup G] (I : Letter e σ S X a)
    (hf : ∀ g, All (f g)) (h : Velocity e S X f x) (k : HasLine e S X z w)
    (hx : All x) (hz : All z) (hw : All w) (n : ℕ) (g : G) :
    HasDerivAt (fun t : ℝ => product (sample σ f n (g * e.exp (t • X)))
      (shifted σ S z n (g * e.exp (t • X))))
      ((2^n:ℝ)^a • (product (shifted σ S x n g) (shifted σ S z n g) +
        product (sample σ f n g) (shifted σ S w n g))) 0 := by
  have rx := shifted_regular σ I.spatial I.strong hx n
  have rw' := shifted_regular σ I.spatial I.strong hw n
  have hz' := (shifted_regular σ I.spatial I.strong hz n).all
  have hf' (g : G) : All (sample σ f n g) := hf _
  have hh := line_product hf' hz' (rx.smul (continuous_const (y := (2^n:ℝ)^a)))
    (rw'.smul (continuous_const (y := (2^n:ℝ)^a))) (I.derivative h n) (I.shifted_derivative k n) g
  rw [product_comm _ (shifted σ S z n g),product_smul (hz' g) (rx.all g),product_comm _ (shifted σ S x n g),
    product_smul (hf' g) (rw'.all g),← smul_add] at hh
  exact hh

end QINilpotent.PaperI.Areas
