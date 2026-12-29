module

public import QINilpotent.PaperI.ExteriorWindow.Layout
public import QINilpotent.PaperI.ExteriorWindow.Return
public import QINilpotent.PaperI.ExteriorSymbol.Theorem

/-! On a three-letter list the differentiated estimates transfer separately. Only the combined system is used for return. -/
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
variable (h : Signal e S α)
namespace Signal
variable {X Y : L} {a b : ℝ} {m : ℕ}
    (hb : 1 < b) (ha : 0 < a)
    {R Z U : L} {r s t : ℝ} {k : ℕ}

include hb ha

theorem triple (le : b ≤ 3) (hr : 0 < r) (lay : Layout e X Y R b a Z U r s)
    (hx : PairRelation C m X Y b a (Scalar.integral e S α) h.cont k t)
    (hy : LongLetter C m Y Z a (Scalar.integral e S α) h.cont)
    (hz : PairPower C m R U r s (Scalar.integral e S α) h.cont) :
    Result e S α X b := by
  let W := Free.model (Fin 3 → ℝ) (Nat.succ_pos c)
  let v := Ordered.Data.basis (Fin 3)
  have lc : c ≤ c+1 := Nat.le_succ _
  let M := ![X,Y,R]
  let w := ![b,a,r]
  have pos (j : Fin 3) : 0 < w j := by
    fin_cases j; exact zero_lt_one.trans hb; exact ha; exact hr
  let π := W.hom C lc (v.constr ℝ M)
  let σ := weighted W.substitution v w
  have hπ : Continuous π := W.cont _ _ _
  have x : Corresponds W.e σ π e (W.i (v 0)) X b := maps_letter C W v lc M w pos 0
  have y : Corresponds W.e σ π e (W.i (v 1)) Y a := maps_letter C W v lc M w pos 1
  have z : Corresponds W.e σ π e (W.i (v 2)) R r := maps_letter C W v lc M w pos 2
  obtain ⟨⟨J,cj⟩,K,ck⟩ := lay.lift W.H.smooth C.smooth hπ x y z
  have list := weighted_letters W.substitution v w pos
  obtain ⟨_,_,sh⟩ := list.shrinks W.H v
  apply Transport.with_haar W.H
  intro _ _ ν _ _ _ _ _ _ hν
  let _ := hν
  refine h.return_on C hπ W.H v list (W.letter C lc v M) hν ?_ 0 hb
  obtain ⟨g,_,mx,px⟩ := PairRelation.move (hf := h.cont) W.H (h.additive C) h.strong h.P
    hπ sh hν x y hx
  obtain ⟨my,py⟩ := PairPower.move (hf := h.cont) W.H (h.additive C) h.strong h.P
    hπ sh hν y cj hy.power
  obtain ⟨mz,pz⟩ := PairPower.move (hf := h.cont) W.H (h.additive C) h.strong h.P
    hπ sh hν z ck hz
  obtain ⟨u,box⟩ := h.rough C hπ W.H v list (W.letter C lc v M)
  exact tested W.H v py pz le px
    (Perturb.initial_box ν _ W.e (sample_cont σ (h.cont.comp hπ)) box)

end Signal

end Exterior

end QINilpotent.PaperI
