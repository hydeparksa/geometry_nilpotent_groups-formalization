module

public import QINilpotent.PaperI.MarkSmall.ClassTwo
public import QINilpotent.PaperI.Correction

/-! The second derivative identity in weak form for vectors in the first derivative graph. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} {c : ℕ} (C : CentralFiltration e c)

omit [IsTopologicalGroup G] in
theorem field_orbit (law : smoothLaw e) {u : E} (hu : S.Smooth e u) (a : L) :
    field e a (fun g => S.T g u) = fun g => S.T g (S.D e a u) := by
  funext g
  apply HasDerivAt.unique (field_zero law (show smooth e _ from hu) g a)
  simp_rw [S.mul]
  exact (S.T g).hasFDerivAt.comp_hasDerivAt _ (hu.hasD law a)

omit [IsTopologicalGroup G] in
theorem smooth_D (law : smoothLaw e) {u : E} (hu : S.Smooth e u) (a : L) :
    S.Smooth e (S.D e a u) := by
  have hh := smooth.field (show smooth e _ from hu) law a
  rw [field_orbit law hu] at hh
  exact hh

variable [FiniteDimensional ℝ L]
include C

theorem D_comm {u : E} (hu : S.Smooth e u) (a b : L) :
    S.D e a (S.D e b u) - S.D e b (S.D e a u) = S.D e (e.ad a b) u := by
  have hh := field_commutator (triangular C) C.smooth (show smooth e _ from hu) 1 a b
  have he : PaperII.Weak.bracket (triangular C) a b = e.ad a b :=
    (ExpChart.ad_deriv_apply C.smooth a b).deriv
  rw [field_orbit C.smooth hu b,field_orbit C.smooth hu a,he] at hh
  exact hh

theorem d_closed {x : E} {d : L →ₗ[ℝ] E} (hx : S.Graph e x d)
    (a b : L) (u : E) (hu : S.Smooth e u) :
    ⟪d a,S.D e b u⟫ - ⟪d b,S.D e a u⟫ = ⟪d (e.ad a b),u⟫ := by
  rw [(hx a).skew ((smooth_D C.smooth hu b).hasD C.smooth a),
    (hx b).skew ((smooth_D C.smooth hu a).hasD C.smooth b),
    (hx _).skew (hu.hasD C.smooth _),← D_comm C hu,inner_sub_right]
  abel

end QINilpotent.PaperI.Mark
