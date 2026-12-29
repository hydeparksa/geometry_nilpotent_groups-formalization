module

public import QINilpotent.PaperI.TransportCurl.Theorem
public import QINilpotent.PaperI.TransportAction.Lift
public import QINilpotent.PaperI.TransportList.Theorem

/-! The centred conditional second form plus half the conditional area gives the ambient primitive on every fixed row in the target. -/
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
    {x y dx dy : Hilbert μ} {X Y : L} (P : Spatial S) (strong : S.Strong)
variable {H : Type*} [LieRing H] [LieAlgebra ℝ H] [FiniteDimensional ℝ H]
    {ψ : L →ₗ[ℝ] Values H (Hilbert μ)}
    (hs : Stationary S) (mc : MC e S ψ)
open Detection

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {N : LieIdeal ℝ H} (V : Piece N (second N) U) {q : Dual ℝ H}
    (hn : Attains N ψ) (good : ∀ X, Well (fluct (ψ X))) (hq : Reading N q (avg ψ))
variable [LieModule.IsNilpotent H H] {c : ℕ} (C : CentralFiltration e c)
    {A : Submodule ℝ U} {D : Submodule ℝ L}
    (b : FirstMap e (avg ψ) N)
    (stable : Stable (V.act (avg ψ)) A) (ideal : e.ideal D)
    (inner : D ≤ FirstMap.inner (avg ψ) N)
    {R : Parallel e (mc.rho hs C.smooth hn V).rows}
    (data : InnerData R S (eta V.p ψ) J D)
    (centre : ∀ Y ∈ D, ∀ l, Q S J (eta V.p ψ Y l) = 0)
    (short : ∀ i ∈ A, (tensor V q).T i ∈ shortPairs (costOf e S J (eta V.p ψ)))

omit [IsProbabilityMeasure μ] in
theorem cancel_half (a b c d f g : Hilbert μ) :
    a + b + c - d + (1/2:ℝ) • (f + g + (2:ℝ) • d) =
      (a + (1/2:ℝ) • f) + (b + (1/2:ℝ) • g) + c := by module

omit [IsProbabilityMeasure μ] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem off_off (x : Hilbert μ) : off S (off S x) = off S x :=
  (Space.fixed S ⊤).perp.eq ((Space.fixed S ⊤).perp.mem _)

include P strong good hq stable ideal inner data centre short

theorem corrected :
    ∃ w : A →ₗ[ℝ] D →ₗ[ℝ] Hilbert μ, Twisted e S (tensor V q) (V.p.comp (avg ψ))
      ((eta V.p ψ).compr₂ (Q S J).toLinearMap) stable ideal w := by
  obtain ⟨a,ga,da⟩ := data.conditional_area P strong C (hq.compatible V) stable ideal short
  let w : A →ₗ[ℝ] D →ₗ[ℝ] Hilbert μ :=
    ((zeta S J V q ψ).comp A.subtype).compl₂ D.subtype +
      (1/2:ℝ) • a.compr₂ (off S).toLinearMap
  have ew (i : A) (Y : D) : w i Y = zeta S J V q ψ i Y + (1/2:ℝ) • off S (a i Y) := rfl
  refine ⟨w,fun i Y => ?_,fun i Y => ?_,fun X i Y => ?_⟩
  · exact (zeta_good P V good _ _).add (((ga i Y).centred P).smul _)
  · rw [ew,zeta_apply,map_add,map_smul,off_off,off_off]
  · have d := conditional_curl P strong C.smooth hs mc V hn good hq (data.mem Y.property)
      (inner Y.property) (centre Y Y.property) X i
    have e := d.add (((da X i Y).proj (Space.fixed S ⊤).perp).smul (1/2:ℝ))
    rw [map_add,map_add,map_smul,cancel_half] at e
    exact e

include b in
theorem conditional_primitive {l : Dual ℝ U}
    (hl : l ∈ LinearMap.range (target (tensor V q) (V.p.comp (avg ψ)) A D))
    (fixed : ∀ X, l.comp (V.act (avg ψ) X) = 0) :
    ∃ x : Hilbert μ, Good x ∧ ∀ X, S.HasD e X x (Q S J (eta V.p ψ X l)) := by
  obtain ⟨w,hw⟩ := corrected P strong hs mc V hn good hq C stable ideal inner data centre short
  exact hw.primitive C (hq.compatible V) (fun X _ hy => b.intertwine V X (inner hy)) hl fixed

end QINilpotent.PaperI.Transport
