module

public import QINilpotent.PaperI.ExteriorCost.Area
public import QINilpotent.PaperI.ExteriorCost.Line

/-! The two non-stationary errors in the exterior tower. The vertical
error uses the area on a single arm. The horizontal error uses only box bounds. -/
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
open Detection Loops Transport
variable {M U : Type*} [LieRing M] [LieAlgebra ℝ M] [FiniteDimensional ℝ M]
    [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
    {I : LieIdeal ℝ M} {V : Piece I (Mark.second I) U} {p : Dual ℝ M}
    {n : ℕ} {A : Ordered.Diagonal (Detection.tensor V p) (Fin n)} {i : Fin n}
    (m : Measurement V p A (Mark.avg θ) X i)
    (kill : ∀ a ∈ Detection.fourth I, p a = 0)
    (mc : MC e S θ) (hn : Attains I θ)
    (hs : Stationary S) (law : smoothLaw e)
    (good : ∀ z, Well (fluct (θ z)))
variable (hy : Y ∈ FirstMap.inner (Mark.avg θ) I)
    {r : ℝ} (pass : V.p (Mark.avg θ Y) - r • A.s i ∈ (Detection.tensor V p).common)
    (strong : S.Strong) (hc : Central I)
    (image : ∀ a v, V.act (Mark.avg θ) a v ∈ (Detection.tensor V p).first)
variable {c : ℕ} (C : CentralFiltration e c)
variable {H W : Type*} [Group H] [MetricSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {d : ExpChart H W}
    [MeasurableSpace H] [BorelSpace H] {ν : Measure H} [IsHaarMeasure ν]
    [SFinite ν] [ν.IsMulRightInvariant] [ν.IsInvInvariant]
    [MeasurableSpace W] [BorelSpace W]
    {σ : DyadicLaw H} {π : H →* G} {Q : W} {a b d₀ q : ℝ} (P : Spatial S)
    (hπ : Continuous π) (t : Shrinks σ d d₀ q) (dlaw : smoothLaw d)
    (hν : IsAddHaarMeasure (ν.map d.exp.symm))
    (ha : 4 < a) (hb : b ≤ 3) (le : b+2 ≤ a)
    (reg : ∀ j, Areas.Regular (regular e S θ V (A.x j) ∘ π))
    (box : ∀ j, BoxCost (incomingCost a) (sample σ (regular e S θ V (A.x j) ∘ π)))
    (Y' : Letter d σ (Transfer.pull S π) Q a)
    (onY : ∀ s : ℝ, π (d.exp (s • Q)) = e.exp (s • Y))
    (yx : ∀ j, RayPower e (errorSize V (A.x j) e S θ) Y (5/24))
    (yp : ∀ j, RayPower e (errorSize V (A.p j) e S θ) Y (17/24))
namespace Measurement

include good in
omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ L] in
theorem speed_moments (V : Piece I (Mark.second I) U) (x : L) (l : Dual ℝ U) :
    PolyMoments μ (eta V.p θ x l) :=
  (good x (l.comp V.p)).poly

include strong P good hπ t dlaw hν ha reg box
include mc hn hs image C Y' onY yx yp in
theorem vertical_error [LieModule.IsNilpotent M M] :
    Charge d ν σ π 1 (m.paid e S Y) := by
  refine Charge.add (Charge.shift P strong hπ t dlaw hν (good Y m.φ).poly zero_le_one)
    (Charge.sum (fun j => Charge.smul ?_ _))
  have x := speed_moments good V Y (A.x j)
  have y := speed_moments good V Y (A.p j)
  exact Charge.area dlaw Y' ha x y (reg j)
    (scalar_on_list onY C strong (closed mc hn hs C.smooth _ (regular_zero V p A _ image j)))
    (box j) (scalar_fresh (α := (eta V.p θ).flip (A.x j)) onY Y' x.all (yx j))
    (scalar_fresh (α := (eta V.p θ).flip (A.p j)) onY Y' y.all (yp j))

include hb le in
omit [SFinite ν] [ν.IsMulRightInvariant] [FiniteDimensional ℝ U] [FiniteDimensional ℝ L]
    [IsTopologicalGroup G] in
theorem horizontal_error :
    Charge d ν σ π (1+a-b) (m.horizontal e S) := by
  refine Charge.add (Charge.shift P strong hπ t dlaw hν (good X m.φ).poly (by linarith))
    (Charge.sum (fun j => Charge.smul ?_ _))
  exact Charge.corrected (reg j) (speed_moments good V X (A.p j)) (box j) _ ha hb le P strong hπ

include hb le in
omit [SFinite ν] [ν.IsMulRightInvariant] [FiniteDimensional ℝ U] [FiniteDimensional ℝ L]
    [IsTopologicalGroup G] in
theorem sources (h₀ : 0 < b) (ht : b * (m.k+1:ℝ) ≤ a+1) (j : ℕ) (hj : j < m.k+1) :
    Charge d ν σ π (1+a-b*(j+1:ℝ)) (m.source e S j) := by
  cases j with
  | zero =>
    rw [source,Nat.cast_zero,zero_add,mul_one]
    exact m.horizontal_error good strong P hπ t dlaw hν ha hb le reg box
  | succ j =>
    rw [source]
    refine Charge.shift P strong hπ t dlaw hν (speed_moments good V X _) ?_
    have hj' : ((j+1:ℕ):ℝ) ≤ (m.k:ℝ) := by exact_mod_cast (show j+1 ≤ m.k by omega)
    linarith [mul_le_mul_of_nonneg_left (add_le_add_left hj' 1) h₀.le]

end Measurement

end Exterior

end QINilpotent.PaperI
