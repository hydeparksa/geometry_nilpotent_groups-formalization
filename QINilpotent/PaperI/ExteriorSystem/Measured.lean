module

public import QINilpotent.PaperI.ExteriorSelect.Kernel
public import QINilpotent.PaperI.ExteriorWeak.Calculus
public import QINilpotent.PaperI.TransportCurl.Theorem

/-! Reading the stationary quadratic bracket with the measurement.
Each term uses precisely one regular row and its corresponding passive row. -/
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

namespace Measurement
variable {x y : Values U (Hilbert μ)}

noncomputable def wedge (A : Ordered.Diagonal (Detection.tensor V p) (Fin n)) (j : Fin n)
    (x y : Values U (Hilbert μ)) :=
  Areas.product (x (A.x j)) (y (A.p j)) - Areas.product (y (A.x j)) (x (A.p j))

omit [FiniteDimensional ℝ L] in
theorem expand (hx : Well x) (hy : Well y) :
    bi ((Detection.tensor V p).T m.v) x y =
      ∑ j, A.x j m.v • wedge A j x y := by
  let B : (U →ₗ[ℝ] Dual ℝ U) →ₗ[ℝ] Hilbert μ := {
    toFun f := bi f x y
    map_add' := bi_add hx hy
    map_smul' t f := bi_smul hx hy f t }
  have eq : (Detection.tensor V p).T m.v =
      ∑ j, A.x j m.v • ((A.x j).smulRight (A.p j) + (-1:ℝ) • (A.p j).smulRight (A.x j)) := by
    ext a b
    rw [A.tensor]
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.add_apply,
      LinearMap.smulRight_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  change B _ = _
  rw [eq,_root_.map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,map_add,map_smul]
  change A.x j m.v • (bi _ x y + (-1:ℝ) • bi _ x y) = _
  rw [bi_rank_one hx hy,bi_rank_one hx hy,neg_one_smul,product_comm (x (A.p j)),
    ← sub_eq_add_neg]
  rfl

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ U] in
include kill in
theorem bracket {a b : M} (ha : a ∈ I) (hb : b ∈ I) :
    m.φ ⁅a,b⁆ = (Detection.tensor V p).T m.v (V.p a) (V.p b) := by
  rw [m.second _ (LieSubmodule.lie_mem_lie ha hb),psi_apply,
    Powers.second_bracket V p kill _ ha hb]

omit [FiniteDimensional ℝ L] in
include kill hn good in
theorem quadratic {r : Values M (Hilbert μ)}
    (hr : Realises r (fun ω => ⁅rep (fluct (θ X)) ω,rep (fluct (θ Y)) ω⁆)) :
    r m.φ = ∑ j, A.x j m.v • wedge A j (eta V.p θ X) (eta V.p θ Y) := by
  have well (Z : L) : Well (eta V.p θ Z) := fun l => good _ (l.comp V.p)
  rw [← m.expand (well _) (well _)]
  apply Lp.ext
  filter_upwards [hn X,hn Y,hr m.φ,bi_real ((Detection.tensor V p).T m.v) (well X) (well Y)
    ((rep_real _).push V.p) ((rep_real _).push V.p)] with ω a b c d
  rw [c,d]
  exact m.bracket kill a b

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ U] in
include hn in
theorem linear :
    push (Mark.bracket M (Mark.avg θ X)) (fluct (θ Y)) m.φ = eta V.p θ Y m.ℓ :=
  (hn Y).row (f := m.φ.comp (Mark.bracket M (Mark.avg θ X))) (g := m.ℓ.comp V.p) m.descend

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ U] in
include hn kill in
theorem mixed (hy : Y ∈ FirstMap.inner (Mark.avg θ) I) :
    push (Mark.bracket M (Mark.avg θ Y)) (fluct (θ X)) m.φ =
      eta V.p θ X ((Detection.tensor V p).T m.v (V.p (Mark.avg θ Y))) :=
  (hn X).row (f := m.φ.comp (Mark.bracket M (Mark.avg θ Y)))
    (g := ((Detection.tensor V p).T m.v (V.p (Mark.avg θ Y))).comp V.p)
    (fun _ hz => m.bracket kill hy hz)

end Measurement

end Exterior

end QINilpotent.PaperI
