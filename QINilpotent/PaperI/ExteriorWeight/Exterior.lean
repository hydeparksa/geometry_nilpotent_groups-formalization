module

public import QINilpotent.PaperI.ExteriorWeight.Pair

/-! The differentiated exterior equation on each free pair with the
prescribed two lengths. All regular rows fit into the same box. -/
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
variable [LieModule.IsNilpotent M M] {c : ℕ} (C : CentralFiltration e c)
variable (F : FirstMap e (Mark.avg θ) I)
    (ins : Inside (Detection.tensor V p) (F.D C) (F.DOver V C (Detection.tensor V p).first)
      (fun l => errorSize V l e S θ))
    (hY : V.p (Mark.avg θ Y) = A.s i) (P : Spatial S)
    {a b : ℝ} (ha : 4 < a) (hb : b ≤ 3) (le : b+2 ≤ a)
    (h₀ : 0 < b) (ht : b * (m.k+1:ℝ) ≤ a+1) (degree : m.coeff ≠ 0 → a = b*m.k+3)
    (hx : ∀ j, RayPower e (errorSize V (A.x j) e S θ) X (17/12/b))
namespace Measurement

include kill mc hn hs good hy strong hc image C F ins hY P ha hb le h₀ ht degree hx

theorem thirdX (step : ℕ) :
    PairRelation C step X Y b a (regular e S θ V (A.x i)) (integral_continuous strong)
      m.k m.coeff := by
  intro k W v lc lm _ _ _ _ ν _ _ _ _ hν π σ u
  let Z := fun j : Bool => cond j Y X
  let w := fun j : Bool => cond j a b
  have pos (j : Bool) : 0 < w j := by cases j; exact h₀; exact lt_trans (by norm_num) ha
  have X' : Corresponds W.e σ π e (W.i (v false)) X b := maps_letter C W v lc Z w pos false
  have Y' : Corresponds W.e σ π e (W.i (v true)) Y a := maps_letter C W v lc Z w pos true
  have hπ : Continuous π := W.cont _ _ _
  have mem : Y ∈ FirstMap.over (Mark.avg θ) V (Detection.tensor V p).first := by
    refine ⟨hy,?_⟩
    change V.p (Mark.avg θ Y) ∈ (Detection.tensor V p).first
    rw [hY]; exact A.s_mem i
  have onY := C.exp_mem (F.over_closed V (Detection.tensor V p).first)
  have yx (j : Fin n) : RayPower e (errorSize V (A.x j) e S θ) Y (5/24) :=
    (ins.passive A j (by norm_num)).ray onY mem (by norm_num)
  have yp (j : Fin n) : RayPower e (errorSize V (A.p j) e S θ) Y (17/24) :=
    (ins.measured A j (by norm_num)).ray onY mem (by norm_num)
  have : LocallyCompactSpace W.G := W.e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have hv (Z : L) : Well (eta V.p θ Z) := fun l => good Z (l.comp V.p)
  have reg (j : Fin n) : Areas.Regular (regular e S θ V (A.x j) ∘ π) :=
    scalar_regular P strong hv hπ _
  have list := weighted_letters W.substitution v w pos
  obtain ⟨_,_,t⟩ := list.shrinks W.H v
  have box (j : Fin n) :
      BoxCost (incomingCost a) (sample σ (regular e S θ V (A.x j) ∘ π)) := by
    refine Powers.box_of_rays W.H v list (pullSpatial P π) ?_ (reg j) ?_
    · intro g h
      rw [Function.comp_apply,map_mul,regular]
      exact Scalar.cocycle C strong (closed mc hn hs C.smooth _
        (regular_zero V p A _ image j)) _ _
    rintro (_|_)
    · refine ⟨17/12/b,?_,(Powers.power_on_letter C W v Z lc
        (w := errorSize V (A.x j) e S θ) false).mpr (hx j)⟩
      change b * (17/12/b) ≤ _
      rw [mul_div_cancel₀ _ h₀.ne']
      exact le_max_left _ _
    exact ⟨5/24,le_max_right _ _,(Powers.power_on_letter C W v Z lc
      (w := errorSize V (A.x j) e S θ) true).mpr (yx j)⟩
  exact m.on_list kill mc hn hs good hy strong hc image C P hπ t hν ha hb le reg box
    yx yp W.H X' Y' F hY h₀ ht degree

end Measurement

end Exterior

end QINilpotent.PaperI
