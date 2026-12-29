module

public import QINilpotent.PaperI.Simultaneous.Least

/-! The same isomorphism realises the ordinary marking and every intrinsic marking in the fixed gauge. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open PaperII Detection Mark Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace
open OneThird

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
    (reg : UniformFirst e (ordinary F (Q.project 0)))
    {B : Set G} {R : Set H} (b₀ : IsCompact B) (b₁ : B ∈ 𝓝 (1 : G))
    (cpt : IsCompact R) (r₁ : R ∈ 𝓝 (1 : H)) {K : ℕ}
    (qi : ∀ ω, WordQI B R K (originalMap F ω))
    (hc : OnCompacts μ F.b) (one : ∀ ω, F.b 1 ω = 0)

include Q C h mom reg b₀ b₁ cpt r₁ qi hc one
universe w
variable (FR : Heat.Input.{0,w})
include FR

variable {P : ℕ → Space S} (hP : Common e P)
    (Λ : (ℕ → ℝ) →ₗ[ℝ] ℝ) (correct : ∀ t a, Tendsto t atTop (𝓝 a) → Λ t = a)
include hP correct
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (O : Ordinary d V W) 

set_option maxHeartbeats 800000 in
theorem Cocycle.Marked.simultaneous :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    let _ : LieModule.IsNilpotent M M := nilpotence D
    let _ := ExpChart.lieRing C.smooth
    let _ := ExpChart.lieAlgebra C.smooth
    ∀ (I : LieIdeal ℝ M) (_least : F.Least e S I.toSubmodule) (hz : Cocycle.Realising I.toSubmodule Z),
    let mc := (hz.changed D h Q).mc D C
    ∃ B : L ≃ₗ⁅ℝ⁆ M,
      (∀ J : LieIdeal ℝ M, F.Attained e S J.toSubmodule →
        ∃ hj : Attains J Z.ψ,
          mc.Matches h.stationary C.smooth hj (Piece.standard (second_le J))
            (Piece.standard (third_le J)) hP Λ B.toLinearEquiv.toLinearMap) ∧
      (∀ a, O.p (B a) = Z.a₀ O a) ∧
      ∀ z, (∀ j, Plain e (P j) (Z.original O) (z j)) →
        ∀ a (f : Dual ℝ W), f (O.q (B a)) = Λ (fun j => f (Z.qseq O z j a)) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  let _ := ExpChart.lieRing C.smooth
  let _ := ExpChart.lieAlgebra C.smooth
  intro _ _ _ _ _ I least hz mc
  obtain ⟨B,hb⟩ := h.least_lift Q C mom reg b₀ b₁ cpt r₁ qi hc one FR hP Λ correct I least hz
  have hn := (Cocycle.concentrated_iff D I).mp hz.attained
  refine ⟨B,fun J hj => ?_,fun a => ?_,fun z hz' => ?_⟩
  · have le : I ≤ J := least.le (J := J.toSubmodule) (fun _ _ hx => J.lie_mem hx) hj
    exact hb.project h.stationary C.smooth mc hn _ _ hP le _ _ Λ
  · have he := kill_second O.p O.kill I _ (hb a).1
    rw [map_sub,sub_eq_zero] at he
    exact he.trans (Z.unchanged O h.stationary a)
  · exact (Z.ordinary_of_intrinsic O h.stationary D C hP (hz.centre O.p O.kill) hz'
      Λ correct I mc hn hb).2

end QINilpotent.PaperI.Scaling
