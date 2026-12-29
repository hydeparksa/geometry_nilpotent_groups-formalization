module

public import QINilpotent.PaperI.LoopMark.Raw
public import QINilpotent.PaperI.PowerMark.System

/-! Rebase in the inner subgroup using the chosen second marking. -/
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

include C h in
omit [FiniteDimensional ℝ U] in
theorem raw_rule :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (_hn : Attains I θ)
      (A : SecondMark e I (avg θ)) (b : FirstMap e (avg θ) I)
      (p : Dual ℝ M) (_kill : ∀ a ∈ fourth I, p a = 0) (x : U),
      let f := firstRow e F A.ref V.p
      let z := fresh e F A.ref V.p
      let k := raw e F A.ref V.p V.s (secondRow V p x)
      ∀ g h : b.D C,
        (f (g*h).val =ᵐ[μ] fun ω => f g.val ω + f h.val (F.shift g.val ω)) ∧
        (k (g*h).val =ᵐ[μ] fun ω => k g.val ω + k h.val (F.shift g.val ω) +
          (tensor V p).T x (f g.val ω) (z h.val (F.shift g.val ω))) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V hn A b p kill x f z k g y
  let J := b.D C
  have hN : d.ideal I.toSubmodule := fun _ _ ht => I.lie_mem ht
  have hc := (Cocycle.concentrated_iff D I).mpr hn
  have inner (g : J) : mean μ (θ (e.exp.symm g.val)) ∈ I.toSubmodule := g.property
  have mem (g : J) : ∀ᵐ ω ∂μ, F.b g.val ω ∈ I :=
    log_inner D (u := J.subtype) h.velocity hN hc inner g
  have inside (g : J) := A.inner (x := e.exp.symm g.val) g.property
  have he : e.exp.symm (g*y).val = e.product (e.exp.symm g.val,e.exp.symm y.val) := by
    rw [ExpChart.product,e.exp.apply_symm_apply,e.exp.apply_symm_apply]
    rfl
  have freshmem := (F.mp g.val).quasiMeasurePreserving.ae (mem y)
  constructor
  · filter_upwards [F.rule g.val y.val,mem g,freshmem] with ω hr hg hy
    change V.p (F.b (g.val*y.val) ω - A.ref (e.exp.symm (g*y).val)) = _
    rw [hr,he,map_sub,marked_first D C I A V,← map_sub]
    exact delta_product D I V _ (inside g) _ hg _ (inside y) _ hy
  filter_upwards [F.rule g.val y.val,mem g,freshmem] with ω hr hg hy
  have eq := marked_pair D C I A (e.exp.symm g.val) (e.exp.symm y.val)
  rw [← he] at eq
  change secondRow V p x (Powers.comparison d _ (A.ref (e.exp.symm (g*y).val))
    (F.b (g.val*y.val) ω)) = _
  rw [hr,compare_second D I V p kill _ (inside (g*y))
    _ (D.product_mem hN.closedUnder hg hy) _
    (D.product_mem hN.closedUnder (inside g) (inside y)) eq]
  exact rebase D I V p kill _ (inside g) _ hg _ (inside y) _ hy x

end QINilpotent.PaperI.Loops
