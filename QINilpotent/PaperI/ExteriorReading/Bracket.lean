module

public import QINilpotent.PaperI.ExteriorReading.Middle

/-! The middle row of the table. The reading on the joint kernel gives a
pure power along its bottom letter, independently of the exterior length. -/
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
    {ι : Type*} [Fintype ι] [DecidableEq ι]

include Q C h mom

theorem thirdJ :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (Mark.second I) U) (hn : Attains I θ)
      (p : Dual ℝ M) (_kill : ∀ a ∈ fourth I, p a = 0),
    let T := tensor V p
    let b := h.firstMap D C I hn
    let w := fun l => errorSize V l e S θ
    let J := b.DOver V C T.first
    ∀ (A : Ordered.Diagonal T ι), Inside T (b.D C) J w →
    ∀ i, ∀ Y ∈ FirstMap.inner (avg θ) I, V.p (avg θ Y) = A.s i →
    ∀ Z₀ ∈ FirstMap.inner (avg θ) I, V.p (avg θ Z₀) ∈ both A i → ∀ a : ℝ, 0 < a →
    PairPower C m Z₀ Y a a (regular e S θ V (A.x i)) (integral_continuous h.strong) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I V hn p kill T b w J A ins i Y hy mark Z₀ hZ hz₀ a ha
    k W v lc lm _ _ _ _ ν _ _ _ _ hν π σ u
  let Z := fun j : Bool => cond j Y Z₀
  have hz (a : Bool) : Z a ∈ FirstMap.inner (avg θ) I := by cases a; exact hZ; exact hy
  obtain ⟨sys⟩ := Loops.free_system Q C h mom W v Z lc lm I V hn p kill hz
  let f := fun l g => Scalar.integral e S ((eta V.p θ).flip l) (π g)
  have lift (l : Dual ℝ U) (t : ℝ) (a : Bool) :
      Ray W.e f (W.i (v a)) l t ↔ RayPower e (w l) (Z a) t :=
    power_on_letter C W v Z lc (w := w l) a
  have raw : RawRows W.e (fun a => W.i (v a)) f := fun l a =>
    (lift _ _ _).mpr ((inner_bounds (D := D) C h mom I V hn).raw l (Z a))
  have mem : Y ∈ FirstMap.over (avg θ) V T.first := by
    refine ⟨hy,?_⟩
    change V.p (avg θ Y) ∈ T.first
    rw [mark]; exact A.s_mem i
  have onY := C.exp_mem (b.over_closed V T.first)
  have onZ := C.exp_mem (b.over_closed V (both A i))
  have full (l : Bool) (x : ℝ) (hx : 1/3 < x) :=
    (lift (A.x i) x l).mpr ((ins.active A i hx).ray (b.exp_mem C) (hz _) (by linarith))
  have meas (l : Bool) (x : ℝ) (hx : 2/3 < x) : Ray W.e f (W.i (v l)) (A.p i) x := by
    apply (lift _ _ _).mpr
    cases l
    · exact ((row_kernel Q C h mom I V hn p kill A ins).measured i x hx).ray onZ
        ⟨hZ,hz₀⟩ (by linarith)
    exact (ins.measured A i hx).ray onY mem (by linarith)
  have list := weighted_letters W.substitution v (fun j : Bool => cond j a a)
    (by intro j; cases j <;> exact ha)
  change Letters σ W.e (fun j => W.i (v j)) (fun j : Bool => cond j a a) at list
  rw [show (fun j : Bool => cond j a a) = fun _ => a by funext l; cases l <;> rfl] at list
  have eq := physical_row h.strong (W.cont _ _ _) sys ν σ (A.x i) 1
  change atHeight 1 (sys.R.source W.e ν σ (A.x i)) = u at eq
  rw [← eq]
  exact read_middle A i W.H v sys hν raw ha list full meas hz₀ mark

end Exterior

end QINilpotent.PaperI
