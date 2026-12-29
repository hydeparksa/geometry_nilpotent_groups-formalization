module

public import QINilpotent.PaperI.LoopMark.Basic
public import QINilpotent.PaperI.CommonLimit

/-! Existence of a second-order marking by the common primitive argument of §2. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)} {F : Cocycle μ G d}
    {m : ℕ} (D : CentralFiltration d m) {c : ℕ} (C : CentralFiltration e c)
    (h : F.Marked e S θ) (mom : ∀ t, PolyMoments μ (rep (θ t)))
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]

include h C in
theorem second_mark :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (_V : Piece I (second I) U) (_hn : Attains I θ),
      Nonempty (SecondMark e I (avg θ)) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  let _ := ExpChart.lieRing C.smooth
  let _ := ExpChart.lieAlgebra C.smooth
  intro _ _ I V hn
  obtain ⟨B,hB⟩ := h.cuts C
  have mc := h.mc D C
  obtain ⟨F₀,hF⟩ := PaperI.limit_exists
  let P : Submodule ℝ (ℕ → ℝ) := ⊤
  let W := Piece.standard (third_le I)
  obtain ⟨A,k,ha,_⟩ := mc.co_second h.stationary C.smooth hn V W hB h.strong
    P (F₀.comp P.subtype) le_top (fun f a hf => hF f a hf) (fun _ _ => Submodule.mem_top)
  let r := avg θ + W.s.comp k
  refine ⟨⟨r,?_,?_⟩⟩
  · intro x
    change avg θ x + W.s (k x) - avg θ x ∈ _
    rw [add_sub_cancel_left]
    exact W.mem _
  · intro x y
    apply (Submodule.Quotient.mk_eq_zero (third I).toSubmodule).mp
    change (third I).mkQ (r ⁅x,y⁆ - ⁅r x,r y⁆) = 0
    have hh (z : L) : (third I).mkQ (r z) = A z := (ha z).symm
    rw [map_sub,LieHom.map_lie,hh,hh,hh,LieHom.map_lie,sub_self]

end QINilpotent.PaperI.Loops
