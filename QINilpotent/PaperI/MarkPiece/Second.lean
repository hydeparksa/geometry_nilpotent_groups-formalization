module

public import QINilpotent.PaperI.MarkPiece.Primitive

/-! Paper I §2, co:second. Matching modulo the third lower central term of any attained ideal. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {H : Type*} [LieRing H] [LieAlgebra ℝ H] [FiniteDimensional ℝ H]
    {ψ : L →ₗ[ℝ] Values H (Hilbert μ)}
variable {U : Type*} [AddCommGroup U] [Module ℝ U] {N : LieIdeal ℝ H}
variable (hS : Stationary S) (law : smoothLaw e) (h : MC e S ψ) (hn : Attains N ψ)
variable [FiniteDimensional ℝ U] {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (V : Piece N (second N) U) (T : Piece (second N) (third N) W)
variable [LieModule.IsNilpotent H H] [FiniteDimensional ℝ L]
    {P : ℕ → Space S} (hP : Common e P)
variable (strong : S.Strong) (D : Submodule ℝ (ℕ → ℝ)) (F : D →ₗ[ℝ] ℝ)
    (contains : converging ≤ D)
    (correct : ∀ (u : D) (a : ℝ), Tendsto (u : ℕ → ℝ) atTop (𝓝 a) → F u = a)

namespace MC

noncomputable def correction (j : ℕ) : L →ₗ[ℝ] W :=
  K (beta V T) (P j) (h.prim hS law hn V hP j) (eta V.p ψ)

variable (dom : ∀ x (f : W →ₗ[ℝ] ℝ), (fun j => f (h.correction hS law hn V T hP j x)) ∈ D)
include strong contains correct

theorem lift {B : Type*} [LieRing B] [LieAlgebra ℝ B] (q : H →ₗ⁅ℝ⁆ B)
    (hq : ∀ x ∈ third N, q x = 0) :
    let _ := ExpChart.lieRing law
    let _ := ExpChart.lieAlgebra law
    ∃ (A₂ : L →ₗ⁅ℝ⁆ B) (k : L →ₗ[ℝ] W), (∀ x, A₂ x = q (avg ψ x + T.s (k x))) ∧
      ∀ x (f : W →ₗ[ℝ] ℝ), f (k x) = F ⟨_,dom x f⟩ := by
  obtain ⟨b,k,hb,hk⟩ := Mark.co_second (beta V T) strong law (h.eta_closed hS law hn V)
    (h.solves hS law hn V hP) (beta_skew V T) (T.act (avg ψ))
    (beta_action (avg ψ) V T) hP (eta_centred hS V.p)
    (q.toLinearMap.comp (avg ψ)) (into T q) (into_abelian T q hq)
    (into_action (avg ψ) T q hq) (h.into_beta hS law hn V T q hq) D F contains correct dom
  refine ⟨b,k,fun x => ?_,hk⟩
  rw [map_add]
  exact hb x

theorem co_second :
    let _ := ExpChart.lieRing law
    let _ := ExpChart.lieAlgebra law
    ∃ (A₂ : L →ₗ⁅ℝ⁆ H ⧸ third N) (k : L →ₗ[ℝ] W),
      (∀ x, A₂ x = (third N).mkQ (avg ψ x + T.s (k x))) ∧
      ∀ x (f : W →ₗ[ℝ] ℝ), f (k x) = F ⟨_,dom x f⟩ :=
  h.lift hS law hn V T hP strong D F contains correct dom (third N).mkQ
    (fun _ hx => (Submodule.Quotient.mk_eq_zero (third N).toSubmodule).mpr hx)

end MC

end QINilpotent.PaperI.Mark
