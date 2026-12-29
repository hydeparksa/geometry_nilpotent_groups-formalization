module

public import QINilpotent.PaperI.ExteriorCost.Fields
public import QINilpotent.PaperI.ExteriorWeight.Mapping

/-! The exterior relation on the physical pair. It is convenient to
keep the number of brackets independent of the chosen row. -/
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
variable [LieModule.IsNilpotent M M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : E →ₗ[ℝ] W} {δ : Dilations H} {c' : ℕ} (T : Stratified d δ l c')
    {P' : W} (x : Corresponds d σ π e P' X b) (y : Corresponds d σ π e Q Y a)
    (F : FirstMap e (Mark.avg θ) I) (hY : V.p (Mark.avg θ Y) = A.s i)
    (h₀ : 0 < b) (ht : b * (m.k+1:ℝ) ≤ a+1) (degree : m.coeff ≠ 0 → a = b*m.k+3)
namespace Measurement

include kill mc hn hs good hy strong hc image C P hπ t hν ha hb le reg box yx yp T x y F hY h₀ ht degree

theorem on_list :
    ∃ f : ℕ → ℝ, (m.coeff = 0 → f = 0) ∧ Relation T (ν.map d.exp.symm)
      P' (fun j => (d.ad P' ^ j) Q) b m.k (c+1) 0 f (atHeight 1
        (sampled d ν σ (regular e S θ V (A.x i) ∘ π) ((integral_continuous strong).comp hπ))) := by
  let R := P.fourthAction strong
  have B := m.tower (R := R) kill mc hn hs good hy strong hc image C F hY
  let r (n : ℕ) := π ∘ σ.act n
  have hr (n : ℕ) : Continuous (r n) := hπ.comp (σ.cont _)
  let law := stratifiedLaw T
  have Z : Letter d σ (Transfer.pull S π) Q a :=
    ⟨pullSpatial P π,pullStrong strong hπ,by linarith,y.eig⟩
  have paid := m.vertical_error mc hn hs good strong image C P hπ t law hν ha reg box Z
    y.phys yx yp
  have move := m.sources good strong P hπ t law hν ha hb le reg box h₀ ht
  refine B.transfer (a := a) (b := b) (Q := fun j => (d.ad P' ^ j) Q) ν T hν r hr
    strong C.smooth x.scaled (fun j => (x.powers y law C.smooth hπ j).scaled)
    (fun j hj => (move j hj).pull hπ _) ?_ degree
  have he : m.field e S Y 0 0 - regular e S θ V (A.x i) = m.paid e S Y := by
    simp [field,vertical]
  have hC : Continuous (m.paid e S Y) := he ▸ ((B.zc 0 0).sub B.first)
  rw [← pulled.sub ν r hr (B.zc 0 0) B.first,pulled.eq ν r hr (w := hC) he]
  exact paid.pull hπ hC

end Measurement

end Exterior

end QINilpotent.PaperI
