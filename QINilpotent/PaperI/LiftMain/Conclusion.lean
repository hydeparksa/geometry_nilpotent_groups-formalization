module

public import QINilpotent.PaperI.LiftMain.Equiv

/-! Marked rigidity from centrality of the third intrinsic term and cancellation on cycles. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {H N V Z : Type*} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {l : ExpChart N H} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z]
    [IsProbabilityMeasure μ]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {S : Action G (Hilbert μ)}
namespace Change
variable (D : Change e S l) (O : Ordinary l V Z) (hS : Stationary S)
variable {c : ℕ} (C : CentralFiltration l c) [FiniteDimensional ℝ L]
    {d : ℕ} (C₀ : CentralFiltration e d) {P : ℕ → Space S} (hP : Common e P)
variable (strong : S.Strong) (dims : finrank ℝ L = finrank ℝ H)
    (onto : Function.Surjective (D.a₀ O))
    (hc : O.p (mean μ D.b) = 0)
    {z : ℕ → Values V (Hilbert μ)} (hz : ∀ j, Plain e (P j) (D.original O) (z j))
    (M : Submodule ℝ (ℕ → ℝ)) (F : M →ₗ[ℝ] ℝ)
    (contains : converging ≤ M)
    (correct : ∀ (u : M) (a : ℝ), Tendsto (u : ℕ → ℝ) atTop (𝓝 a) → F u = a)
    (dom : ∀ a (f : Z →ₗ[ℝ] ℝ), (fun j => f (D.qseq O z j a)) ∈ M)

include hS hP strong dims onto hc hz contains correct in
theorem marked_of_cycles :
    let _ := ExpChart.lieRing O.smooth
    let _ := ExpChart.lieAlgebra O.smooth
    let _ : LieModule.IsNilpotent H H := nilpotence C
    let _ := ExpChart.lieRing C₀.smooth
    let _ := ExpChart.lieAlgebra C₀.smooth
    (∀ y : H, O.p y = 0 → y ∈ layer H 1) →
    ∀ (h : MC e S D.ψ) (I : LieIdeal ℝ H) (hn : Attains I D.ψ),
      Central I →
      Vanishes e (h.omega hS C₀.smooth hn (Piece.standard (second_le I)) hP) →
      ∃ B : L ≃ₗ⁅ℝ⁆ H, (∀ a, O.p (B a) = D.a₀ O a) ∧
        ∀ a (f : Z →ₗ[ℝ] ℝ), f (O.q (B a)) = F ⟨_,dom a f⟩ := by
  let _ := ExpChart.lieRing O.smooth
  let _ := ExpChart.lieAlgebra O.smooth
  let _ : LieModule.IsNilpotent H H := nilpotence C
  let _ := ExpChart.lieRing C₀.smooth
  let _ := ExpChart.lieAlgebra C₀.smooth
  intro _ _ _ _ _ ker h I hn central cycles
  let Y := Piece.standard (second_le I)
  let W := Piece.standard (third_le I)
  have he (a : L) : O.p (avg D.ψ a) = D.a₀ O a := D.unchanged O hS a
  have first (y : H) : ∃ a : L, y - avg D.ψ a ∈ layer H 1 := by
    obtain ⟨a,ha⟩ := onto (O.p y)
    exact ⟨a,ker _ (by rw [map_sub,he,ha,sub_self])⟩
  have hh := D.le_gaugemark O hS (h.rho_zero hS C₀.smooth hn Y O.p O.kill)
    (hn.project Y O.p O.kill) hP (h.solves hS C₀.smooth hn Y hP) (beta Y W) (O.q.comp W.s)
    (compatible Y W O.p O.q O.γ O.kill O.br) hc hz
  have kill : ∀ x ∈ third I, O.q x = 0 := kill_bracket O.q I (Mark.second I) (by
    intro a _ b hb
    change O.q (l.ad a b) = 0
    rw [O.br,kill_second O.p O.kill I b hb,map_zero])
  obtain ⟨B,hb,hq⟩ := h.after_cycles hS C₀ hn Y W hP strong M F contains correct O.q
    (D.qseq O z) dom central cycles dims first kill hh
  refine ⟨B,fun a => ?_,hq⟩
  have hx := kill_second O.p O.kill I _ (hb a)
  rwa [map_sub,he,sub_eq_zero] at hx

end Change

end QINilpotent.PaperI.Mark
