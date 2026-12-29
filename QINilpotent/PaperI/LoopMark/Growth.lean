module

public import QINilpotent.PaperI.LoopMark.Rule

/-! Applying the sublinear prefix estimate to the physical logarithm. -/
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

include C h mom in
theorem first_small :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (_hn : Attains I θ)
      (A : SecondMark e I (avg θ)) (b : FirstMap e (avg θ) I)
      (B : Set (b.D C)) (_hB : IsCompact B) (l : Dual ℝ U) (p : ℝ≥0∞), p ≠ ∞ →
      Small B (fun g => lpNorm (fun ω => l (firstRow e F A.ref V.p g.val ω)) p μ) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I V hn A b B hB l p hp
  obtain ⟨P,hP⟩ := h.cuts C
  have mc := h.mc D C
  obtain ⟨R⟩ := Mark.transport C D h.stationary I V mc hn
  have hh (g : b.D C) : lpNorm (fun ω => l (firstRow e F A.ref V.p g.val ω)) p μ =
      size p (innerError (S := S) V C b l g) :=
    (lp_ae _ (physical_value (D := D) h I V hn l g.val g.property _ (A.agree V _))).symm
  simp_rw [hh]
  exact inner_little h.stationary C.smooth mc hn V hP R h.strong C b h.acts.spatial l
    (fun a => (Cocycle.eta_moments D mom V.p a l).all) hB p hp

variable (hc : OnCompacts μ F.b)

include C h mom hc in
theorem raw_growth :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (_hn : Attains I θ)
      (A : SecondMark e I (avg θ)) (b : FirstMap e (avg θ) I)
      (p : Dual ℝ M) (_kill : ∀ a ∈ fourth I, p a = 0) (x : U),
      let k := raw e F A.ref V.p V.s (secondRow V p x)
      PowerOn (b.D C) (fun g p => lpNorm (k g) p μ) 2 ∧
        Subquadratic (fun g : b.D C => fun p => lpNorm (k g.val) p μ) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V hn A b p kill x k
  obtain ⟨Q⟩ := split_exists D
  let J := b.D C
  have hw := raw_rule D C h I V hn A b p kill x
  have cont : Continuous J.subtype := continuous_subtypeVal
  have hm := compact_raw e F A.ref V.p V.s (secondRow V p x) hc Q
  exact rebase_growth (origins F J.subtype)
    ((compact_fresh e F A.ref V.p hc).comp cont) ((compact_first e F A.ref V.p hc).comp cont)
    (fun g y => (hw g y).1)
    (fun B hB l => first_small D C h mom I V hn A b B hB l _ (by norm_num))
    (hm.comp cont) (raw_one e F A.ref V.p V.s (secondRow V p x))
    ((tensor V p).T x) (fun g y => (hw g y).2)

end QINilpotent.PaperI.Loops
