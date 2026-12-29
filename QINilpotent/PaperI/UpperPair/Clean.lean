module

public import QINilpotent.PaperI.UpperPair.Physical

/-! A non-empty diagonal system contradicts vanishing on stable pairs when the first section has been corrected. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace
open Transport Discrepancy

universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)} {F : Cocycle μ G d}
    {m : ℕ} {D : CentralFiltration d m} (Q : Split D) {c : ℕ} (C : CentralFiltration e c)
    {Z : Change e S d} (h : F.Marked e S Z.θ) (mom : ∀ t, PolyMoments μ (rep (Z.θ t)))
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    (reg : UniformFirst e (ordinary F (Q.project 0)))
    {B : Set G} {R : Set H} (b₀ : IsCompact B) (b₁ : B ∈ 𝓝 (1 : G))
    (cpt : IsCompact R) (r₁ : R ∈ 𝓝 (1 : H)) {K : ℕ}
    (qi : ∀ ω, WordQI B R K (originalMap F ω))
    (hc : OnCompacts μ F.b) (one : ∀ ω, F.b 1 ω = 0)

include Q C h mom reg b₀ b₁ cpt r₁ qi hc one
universe w
variable (FR : Heat.Input.{0,w})
include FR

set_option maxHeartbeats 800000 in
theorem clean_contradiction {n : ℕ} [Nonempty (Fin n)] :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U)
      (_least : F.Least e S I.toSubmodule) (hz : Cocycle.Realising I.toSubmodule Z)
      (p : Dual ℝ M) (_read : Reading I p (avg Z.ψ)),
    let T := tensor V p
    let b := hz.firstMap D C h I rfl
    let F₀ := residual S Z.ψ V C b
    ∀ (A : Diagonal T (Fin n)), (∀ i y, Loops.tau V p (A.e i) y = 0) →
      stable F₀ ≤ orth (Loops.tau V p) (stable F₀) → False := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V least hz p read T b F₀ A clean zero
  have act := hz.changed D h Q
  have hn := (Cocycle.concentrated_iff D I).mp hz.attained
  have poly := h.after_moments D C mom (hz.gauge h) (hz.twisted D h)
  obtain ⟨inputs,_,all⟩ :=
    scalar_of_least Q C h mom reg b₀ b₁ cpt r₁ qi hc one FR I V least hz p read
  obtain ⟨ex,rates⟩ := all A
  have iso := isotropic D Q h.acts hz.log act C poly reg b₀ b₁ cpt r₁ qi hc one
    I V hn p read.kill A rates zero
  obtain ⟨k,l,P,eq⟩ := select (F₀ T.first) iso.hidden iso.iso (tau_skew V p) clean
  obtain ⟨X,γ,hx,mx,hγ,initial⟩ := lifts (D := D) C act poly T A _ P I V hn rates eq iso
  exact physical Q C act poly FR X hγ I V hn p read.kill A P inputs.rad ex hx mx initial

end QINilpotent.PaperI.Upper
