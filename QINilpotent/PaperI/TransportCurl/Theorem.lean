module

public import QINilpotent.PaperI.TransportCurl.Row
public import QINilpotent.PaperI.TransportCurl.Weak

/-! Paper I, the conditional second equation (curl). A constant curvature term disappears on centring. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)} {J : Subgroup G} [J.Normal]
    {x y dx dy : Hilbert μ} {X Y : L} (P : Spatial S) (strong : S.Strong) (law : smoothLaw e)
variable {H : Type*} [LieRing H] [LieAlgebra ℝ H] [FiniteDimensional ℝ H]
    {ψ : L →ₗ[ℝ] Values H (Hilbert μ)}
    (hs : Stationary S) (mc : MC e S ψ)
open Detection

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {N : LieIdeal ℝ H} (V : Piece N (second N) U) {q : Dual ℝ H}
    (hn : Attains N ψ) (good : ∀ X, Well (fluct (ψ X))) (hq : Reading N q (avg ψ))

noncomputable def zeta (S : Action G (Hilbert μ)) (J : Subgroup G) [J.Normal]
    (V : Piece N (second N) U) (q : Dual ℝ H) (ψ : L →ₗ[ℝ] Values H (Hilbert μ)) :
    U →ₗ[ℝ] L →ₗ[ℝ] Hilbert μ :=
  ((fluct.comp ψ).flip.comp (read V q)).compr₂ ((off S).toLinearMap.comp (Q S J).toLinearMap)

omit [FiniteDimensional ℝ U] [IsTopologicalGroup G] [TopologicalSpace G]
    [FiniteDimensional ℝ L] in
theorem zeta_apply (i : U) (Y : L) :
    zeta S J V q ψ i Y = off S (Q S J (fluct (ψ Y) (read V q i))) := rfl

include P good in
omit [FiniteDimensional ℝ U] [IsTopologicalGroup G] [TopologicalSpace G]
    [FiniteDimensional ℝ L] in
theorem zeta_good (i : U) (Y : L) : Good (zeta S J V q ψ i Y) :=
  (((good Y _).q P J).centred P)

include P strong law hs mc hn good hq in
theorem conditional_curl (mem : ∀ t : ℝ, e.exp (t • Y) ∈ J)
    (hy : Y ∈ FirstMap.inner (avg ψ) N)
    (centre : ∀ l, Q S J (eta V.p ψ Y l) = 0) (X : L) (i : U) :
    S.HasD e X (zeta S J V q ψ i Y)
      (zeta S J V q ψ (V.act (avg ψ) X i) Y + zeta S J V q ψ i (e.ad X Y) +
      Q S J (eta V.p ψ X ((tensor V q).T i (V.p (avg ψ Y)))) -
      off S (Q S J (bi ((tensor V q).T i) (eta V.p ψ X) (eta V.p ψ Y)))) := by
  have hη (Z : L) : Well (eta V.p ψ Z) := fun l => good Z (l.comp V.p)
  refine weak_curl P strong law hs mc mem (read V q i) (good Y _) ?_ ?_
  · exact (((zeta_good P V good _ _).add (zeta_good P V good _ _)).add
      ((hη X _).q P J)).sub ((((hη X).bi (hη Y) _).q P J).centred P)
  intro z hz
  have c := hq.conditional V X i (hn Y) (J := J) (S := S) centre
  have m := hq.mixed V i (hn X) (show avg ψ Y ∈ N from hy)
  have a := hq.quadratic V i (hn X) (hn Y) (hη X) (hη Y) hz
  have cen (l : Dual ℝ U) : off S (Q S J (eta V.p ψ X l)) = Q S J (eta V.p ψ X l) :=
    off_eq (q_centred J (eta_centred hs V.p X l))
  simp only [twistDefect,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.comp_apply,
    map_sub,map_add,c,m,a,sub_neg_eq_add]
  rw [show off S (Q S J (push V.p (fluct (ψ X)) _)) = _ from cen _]
  rw [zeta_apply,zeta_apply,add_comm (off S _)]
  rfl

end QINilpotent.PaperI.Transport
