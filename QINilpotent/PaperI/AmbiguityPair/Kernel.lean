module

public import QINilpotent.PaperI.AmbiguityPair.Common

/-! Both rows have powers with sum less than one on the entire inverse image of the active kernel. -/
@[expose] public section
namespace QINilpotent.PaperI.Ambiguity
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak Mark Scaling
open scoped RealInnerProductSpace ENNReal Pointwise

open PaperII Detection Scaling Areas Transfer Powers Traces Transport Geometry Exterior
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
    {n : ℕ}
include Q C h mom

theorem kernel_powers :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (Mark.second I) U) (hn : Attains I θ)
      (p : Dual ℝ M) (_kill : ∀ a ∈ fourth I, p a = 0),
    let T := tensor V p
    let b := h.firstMap D C I hn
    let w := fun l => errorSize V l e S θ
    let J := b.DOver V C T.first
    ∀ (A : Ordered.Diagonal T (Fin n)), Inside T (b.D C) J w →
      ∀ (i : Fin n) (Y : L), Y ∈ FirstMap.inner (avg θ) I → A.x i (V.p (avg θ Y)) = 0 →
        RayPower e (w (A.x i)) Y (1/4) ∧ RayPower e (w (A.p i)) Y (7/10) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I V hn p kill T b w J A ins i Y hy eq
  have E := row_kernel Q C h mom I V hn p kill A ins
  have m := C.exp_mem (b.over_closed V (A.x i).ker)
  refine ⟨(E.on_row i _ ((ins.fifth A i).trans_lt (by norm_num : (1:ℝ)/5 < 1/4))).ray m
    ⟨hy,eq⟩ (by norm_num),?_⟩
  have B₀ := inner_bounds (D := D) C h mom I V hn
  obtain ⟨Z,hZ⟩ := b.marking_onto V (A.s i)
  have hs : Z.val ∈ FirstMap.over (avg θ) V T.first := by
    refine ⟨Z.property,?_⟩
    change FirstMap.marking (avg θ) V Z ∈ T.first
    rw [hZ]
    exact A.s_mem _
  have lt : (2:ℝ)/3 < 7/10 := by norm_num
  have pow : PowerOn (b.DOver V C (A.x i).ker) (w (A.p i)) (7/10) := by
    refine extend_power (w := fun _ => w (A.p i)) A i C m
      (sub_length (B₀.length _) (fun _ hg => hg.1)) Z.property hZ (by norm_num)
      ((ins.measured A i lt).ray (C.exp_mem (b.over_closed V T.first)) hs (by norm_num)) ?_
    exact fun X hx => (E.measured i _ lt).ray (C.exp_mem (b.over_closed V _)) hx (by norm_num)
  exact pow.ray m ⟨hy,eq⟩ (by norm_num)

end QINilpotent.PaperI.Ambiguity
