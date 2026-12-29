module

public import QINilpotent.PaperI.TransportShort.Rows
public import QINilpotent.PaperI.TransportPrimitive.Theorem
public import QINilpotent.PaperI.LoopList.Centred

/-! The short-pair obstruction for a marked level, conditional only on the ambient minimality conclusion. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

open Detection Traces

universe u

variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)} {F : Cocycle μ G d}
    {m : ℕ} (D : CentralFiltration d m) {c : ℕ} (C : CentralFiltration e c)
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]

def Short (T : Triple U ℝ) (ρ : L → Module.End ℝ U) (S : Action G (Hilbert μ))
    (J : Submodule ℝ U → Subgroup G) (f : Dual ℝ U → G → Hilbert μ)
    (w : Dual ℝ U → G → ℝ≥0∞ → ℝ) :=
  ∀ A B, Stable ρ A → Stable ρ B →
    (∀ i ∈ A, T.T i ∈ shortPairs (fun l => PowerOn (J B) (w l))) →
    ∀ l ∈ obstruction T A B, (∃ p : Hilbert μ, PolyMoments μ p ∧
      ∀ g ∈ J B, S.T g p - p = f l g) → l = 0

def Minimal (e : ExpChart G L) (S : Action G (Hilbert μ)) (ρ : L → Module.End ℝ U)
    (η : L →ₗ[ℝ] Values U (Hilbert μ)) :=
  ∀ l : Dual ℝ U, (∀ X, l.comp (ρ X) = 0) →
    ∀ p : Hilbert μ, Good p → (∀ X, S.HasD e X p (η X l)) → l = 0

variable (h : F.Marked e S θ) (mom : ∀ X, PolyMoments μ (rep (θ X)))

include C h mom in
theorem marked_short :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (hn : Attains I θ)
      (q : Dual ℝ M), Reading I q (avg θ) →
      Minimal e S (V.act (avg θ)) (eta V.p θ) →
      Short (tensor V q) (V.act (avg θ)) S ((h.firstMap D C I hn).DOver V C)
        (scalar e S (eta V.p θ)) (fun l => errorSize V l e S θ) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I V hn q hq minimal A B ha hb short l hl prim
  let b := h.firstMap D C I hn
  let J := b.DOver V C B
  let K := FirstMap.over (avg θ) V B
  let _ : J.Normal := b.normal_over V C hb
  obtain ⟨P,hP⟩ := h.cuts C
  have mc := h.mc D C
  obtain ⟨R⟩ := Mark.transport C D h.stationary I V mc hn
  have good (X : L) : Well (fluct (θ X)) := fun l =>
    (PolyMoments.rows _).mp (mom X).fluctuation l
  have data : InnerData R S (eta V.p θ) J K := {
    group := C.exp_mem (b.over_closed V B)
    good := fun X l => good X (l.comp V.p)
    vanish := fun Y hy => LinearMap.ext (FirstMap.action_zero V hy.1)
    coc := mc.forward h.stationary C.smooth hn V hP R h.strong }
  have centre (Y : L) (hy : Y ∈ K) (l : Dual ℝ U) : Q S J (eta V.p θ Y l) = 0 := by
    apply (Space.fixed S J).kill
    refine (Submodule.mem_orthogonal _ _).mpr fun y hY =>
      Loops.line_centred D C h I V hn Y hy.1 l y (fun t => hY _ (data.mem hy t))
  have onto (y : U) : ∃ X ∈ FirstMap.inner (avg θ) I, (V.p.comp (avg θ)) X = y := by
    obtain ⟨x,hx⟩ := b.marking_onto V y
    exact ⟨x,x.property,hx⟩
  exact inner_exclusion h.acts.spatial h.strong h.stationary mc V hn good hq C b ha
    (b.ideal_over V hb) inf_le_left data centre short minimal (obstruction_range onto hl) prim

end QINilpotent.PaperI.Transport
