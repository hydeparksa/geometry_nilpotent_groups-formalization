module

public import QINilpotent.PaperI.ExteriorWindow.First
public import QINilpotent.PaperI.ExteriorWindow.Endpoint
public import QINilpotent.PaperI.ExteriorWeight.Exterior
public import QINilpotent.PaperI.ExteriorReverse.Theorem
public import QINilpotent.PaperI.ExteriorReading.Window
public import QINilpotent.PaperI.ExteriorReading.Bracket
public import QINilpotent.PaperI.ExteriorSelect.Kernel

/-! The regular rows give scalar centred cocycles on the entire source. The second marking tests just one specified reading at a time. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open Cuts Mark Scaling Areas Transfer Geometry
open scoped RealInnerProductSpace
universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {α : L →ₗ[ℝ] Hilbert μ} {c : ℕ} (C : CentralFiltration e c)
open Detection Loops Transport
variable {M U : Type*} [LieRing M] [LieAlgebra ℝ M] [FiniteDimensional ℝ M]
    [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
    {I : LieIdeal ℝ M} {V : Piece I (Mark.second I) U} {p : Dual ℝ M}
    {n : ℕ} {A : Ordered.Diagonal (tensor V p) (Fin n)} {i : Fin n}
    (mc : MC e S θ) (hn : Attains I θ)
    (hs : Stationary S) (good : ∀ z, Well (fluct (θ z)))
    (strong : S.Strong) (P : Spatial S)
    (image : ∀ a v, V.act (avg θ) a v ∈ (tensor V p).first)

omit [FiniteDimensional ℝ L] in
include mc hn hs good strong P image C in
theorem row_signal [LieModule.IsNilpotent M M] (A : Ordered.Diagonal (tensor V p) (Fin n))
    (i : Fin n) : Signal e S ((eta V.p θ).flip (A.x i)) := by
  refine ⟨strong,⟨P⟩,closed mc hn hs C.smooth _ (regular_zero V p A _ image i),?_,?_⟩
  · exact fun a => Measurement.speed_moments good V a _
  exact fun a => eta_centred hs V.p a (A.x i)

def LongRows (m : ℕ) (V : Piece I (Mark.second I) U) (p : Dual ℝ M)
    (A : Ordered.Diagonal (tensor V p) (Fin n)) (strong : S.Strong)
    (J : SecondMark e I (avg θ)) : Prop :=
  ∀ (i : Fin n) (Y Z : L) (a : ℝ), Y ∈ FirstMap.inner (avg θ) I →
    V.p (avg θ Y) = A.s i → Z ∈ derived e (FirstMap.inner (avg θ) I) →
    psi V p (J.ref Z) = A.x i → 4 < a →
    LongLetter C m Y Z a (regular e S θ V (A.x i)) (integral_continuous strong)

variable (V p A) in
omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ L] in
theorem ref_comm (J : SecondMark e I (avg θ))
    (ref : ∀ y ∈ I, V.p y ∈ (tensor V p).first → ∀ z ∈ Mark.second I, ⁅y,z⁆ = 0)
    {Y Z : L} (hy : Y ∈ FirstMap.inner (avg θ) I) (mark : V.p (avg θ Y) = A.s i)
    (hz : Z ∈ derived e (FirstMap.inner (avg θ) I)) : ⁅J.ref Y,J.ref Z⁆ = 0 := by
  refine ref _ (J.inner hy) ?_ _ (J.derived hz)
  rw [J.agree,mark]
  exact A.s_mem i

end Exterior

end QINilpotent.PaperI
