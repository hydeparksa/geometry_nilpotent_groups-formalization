module

public import QINilpotent.PaperI.ExteriorChain.Pull

/-! The finite array of weak curls used in the exterior relation.
We take a single pullback for every row of the array. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open Cuts Mark Scaling Areas Transfer
open scoped RealInnerProductSpace
universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)} {R : FourthAction S}
    {X Y : L} {u : Fourth μ} {d : L →ₗ[ℝ] Fourth μ}
variable {F : G → Hilbert μ} {Y' : ℕ → L}
    {k N : ℕ} {a b t : ℝ} {z : ℕ → ℕ → G → Hilbert μ} {w : ℕ → G → Hilbert μ}

structure Tower (e : ExpChart G L) (R : FourthAction S) (X : L) (Y' : ℕ → L)
    (k N : ℕ) (t : ℝ) (F : G → Hilbert μ) (z : ℕ → ℕ → G → Hilbert μ)
    (w : ℕ → G → Hilbert μ) : Prop where
  zc : ∀ h j, Continuous (z h j)
  wc : ∀ h, Continuous (w h)
  first : Continuous F
  nil : ∀ h, z h N = 0
  step : ∀ h < k+1, ∀ j, ∃ d : Hilbert μ,
    Curl e R X (Y' j) (z h j) (w h) (z h (j+1) - z (h+1) j + fun _ => d)
  last : ∀ j g, HasDerivAt (fun s : ℝ => t • F (g * e.exp (s • Y' j))) (z (k+1) j g) 0

namespace Tower

variable {H M : Type*} [Group H] [MetricSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d' : ExpChart H M}
    {P : M} {Q : ℕ → M} [MeasurableSpace H] [BorelSpace H] (ν : Measure H)
    [IsHaarMeasure ν] [SFinite ν] [IsMulRightInvariant ν]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {i : E →ₗ[ℝ] M} {δ : Dilations H} {c : ℕ}
    [MeasurableSpace M] [BorelSpace M]
    (T : Stratified d' δ i c) (hν : IsAddHaarMeasure (ν.map d'.exp.symm))
    (r : ℕ → H → G) (hr : ∀ n, Continuous (r n))

variable (strong : S.Strong) (law : smoothLaw e)
    (B : Tower e R X Y' k N t F z w)
    (x : ∀ n g s, r n (g * d'.exp (s • P)) = r n g * e.exp (((2^n:ℝ)^b*s) • X))
    (y : ∀ j n g s, r n (g * d'.exp (s • Q j)) =
      r n g * e.exp (((2^n:ℝ)^(a+b*j)*s) • Y' j))
    (cost : ∀ h < k+1, High (Square μ) (ν.map d'.exp.symm)
      (atHeight (1+a-b*(h+1:ℝ)) (pulled (d' := d') ν r hr (B.wc h))))
include hν strong law x y cost

theorem transfer
    (start : High (Square μ) (ν.map d'.exp.symm) (atHeight 1
      (pulled (d' := d') ν r hr (B.zc 0 0) - pulled ν r hr B.first)))
    (degree : t ≠ 0 → a = b*k+3) :
    ∃ f : ℕ → ℝ, (t = 0 → f = 0) ∧ Relation T (ν.map d'.exp.symm) P Q b k N 0 f
      (atHeight 1 (pulled ν r hr B.first)) := by
  let Z (h j : ℕ) : Family d' μ := pulled ν r hr (B.zc h j)
  refine relation T (z := Z) start ?_ ?_ ?_ degree
  · intro h hh j _
    obtain ⟨d,hc⟩ := B.step h hh j
    have hu := hc.pull ν (stratifiedLaw T) r hr strong law x (y j)
    specialize cost h hh
    refine weighted_step T (Y := Q j) h j ?_ cost (pulled.constant ν r hr T hν d)
    rw [hu]
    exact (pulled.add ν r hr ((B.zc h (j+1)).sub (B.zc (h+1) j)) continuous_const).trans
      (congrArg (· + pulled (d' := d') ν r hr (continuous_const (y := d)))
        (pulled.sub ν r hr (B.zc h (j+1)) (B.zc (h+1) j)))
  · intro h
    exact pulled.zero ν r hr (B.nil h)
  · intro j
    rw [← pulled.scale ν r hr B.first]
    exact pulled.derivative ν (stratifiedLaw T) r hr _ (B.zc _ _) (B.last j) (y j)

end Tower

end Exterior

end QINilpotent.PaperI
