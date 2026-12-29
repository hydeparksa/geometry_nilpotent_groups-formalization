module

public import QINilpotent.PaperI.ExteriorSystem.Equations
public import QINilpotent.PaperI.TransportMotion.Fourth

/-! The shifted first-velocity equations and the terminal letter. All
of the derivatives in this recursion retain the physical marking. -/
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
variable [LieModule.IsNilpotent M M] {c : ℕ} (C : CentralFiltration e c)

namespace Measurement
section
omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ U] [LieModule.IsNilpotent M M]

omit [IsTopologicalGroup G] in
theorem paid_zero : m.paid e S 0 = 0 := by
  funext g
  simp [paid,scalar,multiplied,Areas.product,orbit,fourth_zero]

theorem velocity_nil (j : ℕ) : m.velocity j 0 = 0 := by
  rw [velocity,map_zero,LinearMap.zero_apply]

theorem terminal_speed (Y : L) : m.velocity m.k Y = m.coeff • eta V.p θ Y (A.x i) := by
  rw [velocity,m.terminal,map_smul]

end
include mc hn hs strong hy

theorem middle (law : smoothLaw e) (j : ℕ) :
    Curl e R X Y (orbit S (m.velocity j Y)) (orbit S (m.velocity j X))
      (orbit S (m.velocity j (e.ad X Y)) - orbit S (m.velocity (j+1) Y)) := by
  have he := (twisted (V := V) mc hn hs law hy (X := X) (m.ℓ.comp (V.act (Mark.avg θ) X ^ j))).orbit
    (R := R) strong law
  rw [velocity,velocity,velocity,velocity,pow_succ]
  convert he using 1
  funext g
  rw [Pi.sub_apply,orbit,orbit,orbit,map_sub]
  rfl

omit hy in
include image C in
theorem last :
    ∀ g, HasDerivAt (fun t : ℝ => m.coeff • regular e S θ V (A.x i) (g * e.exp (t • Y)))
      (orbit S (m.velocity m.k Y) g) 0 := by
  intro g
  rw [terminal_speed,orbit,map_smul]
  exact (scalar_velocity C strong (closed mc hn hs C.smooth _ (regular_zero V p A _ image i)) Y
    g).const_smul m.coeff

end Measurement

end Exterior

end QINilpotent.PaperI
