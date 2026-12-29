module

public import QINilpotent.PaperI.ExteriorLong.Linear

/-! On the derived letter the active row costs just over one sixth. The second readings then cost just over five sixths. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open Cuts Mark Detection Scaling Areas Transfer Powers Traces Transport Geometry Ordered Loops
open scoped Classical
universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)} {B : Cocycle μ G d}
    {m : ℕ} {D : CentralFiltration d m} (Q : Split D) {c : ℕ} (C : CentralFiltration e c)
    (h : B.Marked e S θ) (mom : ∀ t, PolyMoments μ (rep (θ t)))
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {n : ℕ} (hc : OnCompacts μ B.b)

include Q C h mom hc

theorem long_kappa :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (Mark.second I) U) (hn : Attains I θ)
      (p : Dual ℝ M) (_kill : ∀ a ∈ fourth I, p a = 0),
    let T := tensor V p
    let b := h.firstMap D C I hn
    let w := fun l => errorSize V l e S θ
    let J := b.DOver V C T.first
    ∀ (A : Ordered.Diagonal T (Fin n)), Inside T (b.D C) J w →
    (∃ f : Flag.Frame T (Fin (finrank ℝ U)),
      GroupPowers e (FirstMap.inner (avg θ) I) (V.p.comp (avg θ)) f w (b.D C) J) →
    ∀ (K : SecondMark e I (avg θ)) (i : Fin n) (Z : L),
    Z ∈ derived e (FirstMap.inner (avg θ) I) → psi V p (K.ref Z) = A.x i →
    ∀ (j : Fin n) (q : ℝ), 5/6 < q →
    RayPower e (Loops.price e B K.ref V.p V.s (secondRow V p (A.e j))) Z q := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V hn p kill T b w J A ins ⟨f,pow⟩ K i Z hz read j q hq
  let r := min (1/2:ℝ) (q-2/3)
  have hr : 1/6 < r := lt_min (by norm_num) (by linarith)
  have hr' : r ∈ Icc (0:ℝ) (1/2) := ⟨by linarith,min_le_left _ _⟩
  have eq : Loops.reader V p (K.ref Z) = A.x i := by
    rw [Loops.reader,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,
      LinearMap.comp_apply,V.kill _ (K.derived hz),map_zero,sub_zero,read]
  have ray : RayPower e (w (Loops.reader V p (K.ref Z))) Z r := by
    rw [eq]
    have h₀ : 0 ≤ 2*r := by linarith
    have d := power_derived C (b.exp_mem C) hz h₀ (ins.active A i (by linarith))
    rwa [show 2*r/2 = r by ring] at d
  refine kappa_linear Q hc I V p K f.e Z q ?_ _
  intro l
  refine Loops.kappa Q C h mom hc I V hn K p kill f pow Z hz r hr' ray l q ?_
  have h₀ : ((1/2:ℚ):ℝ) ≤ f.w l := Rat.cast_le.mpr (f.bounds l).1
  norm_num at h₀
  linarith [show r ≤ q-2/3 from min_le_right _ _]

end Exterior

end QINilpotent.PaperI
