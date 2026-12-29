module

public import QINilpotent.PaperI.TransportPrimitive.Complement
public import QINilpotent.PaperI.TransportPrimitive.Longest
public import QINilpotent.PaperI.TransportCurl.Primitive

/-! Transport of an inner primitive. The only possible obstruction is an ambient primitive on a nonzero row killing the action. -/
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

include P strong good hq stable ideal inner data centre short b in
theorem inner_exclusion
    (minimal : ∀ l : Dual ℝ U, (∀ X, l.comp (V.act (avg ψ) X) = 0) →
      ∀ p : Hilbert μ, Good p → (∀ X, S.HasD e X p (eta V.p ψ X l)) → l = 0)
    {l : Dual ℝ U} (hl : l ∈ LinearMap.range (target (tensor V q) (V.p.comp (avg ψ)) A D))
    (prim : ∃ p : Hilbert μ, PolyMoments μ p ∧
      ∀ g ∈ J, S.T g p - p = scalar e S (eta V.p ψ) l g) : l = 0 := by
  let B := LinearMap.range (target (tensor V q) (V.p.comp (avg ψ)) A D) ⊓
    primitiveRows S J (R.forward strong (eta V.p ψ))
  have ok := hq.compatible V
  have inv (X : L) (m : Dual ℝ U) (hm : m ∈ B) : m.comp (V.act (avg ψ) X) ∈ B :=
    ⟨target_stable stable ideal ok (fun X _ hy => b.intertwine V X (inner hy)) X hm.1,
      data.primitive_stable P strong hm.2 X⟩
  have mem : l ∈ B := by
    obtain ⟨p,hp,k⟩ := prim
    exact ⟨hl,p,hp,fun g hg => (k g hg).trans (data.restrict hg l).symm⟩
  by_contra nz
  obtain ⟨m,hm,ne,fixed⟩ := ok.longest inv mem nz
  have cond := conditional_primitive P strong hs mc V hn good hq C b stable ideal inner
    data centre short hm.1 fixed
  obtain ⟨p,hp,k⟩ := data.complete P strong fixed hm.2 cond
  exact ne (minimal m fixed p hp k)

end QINilpotent.PaperI.Transport
