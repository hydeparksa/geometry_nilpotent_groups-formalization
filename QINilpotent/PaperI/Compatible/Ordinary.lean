module

public import QINilpotent.PaperI.Compatible.Affine
public import QINilpotent.PaperI.LiftMain.Conclusion

/-! Every lift of the intrinsic marking of a centred gauge has the prescribed ordinary markings. -/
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
variable (hc : O.p (mean μ D.b) = 0)
    {z : ℕ → Values V (Hilbert μ)} (hz : ∀ j, Plain e (P j) (D.original O) (z j))
variable (F : (ℕ → ℝ) →ₗ[ℝ] ℝ)
    (correct : ∀ t a, Tendsto t atTop (𝓝 a) → F t = a)

include hc hz correct hP C C₀ hS in
theorem ordinary_of_intrinsic {B : L →ₗ[ℝ] H} :
    let _ := ExpChart.lieRing O.smooth
    let _ := ExpChart.lieAlgebra O.smooth
    let _ : LieModule.IsNilpotent H H := nilpotence C
    ∀ (I : LieIdeal ℝ H) (h : MC e S D.ψ) (hn : Attains I D.ψ),
      h.Matches hS C₀.smooth hn (Piece.standard (second_le I)) (Piece.standard (third_le I)) hP F B →
      (∀ a, O.p (B a) = D.a₀ O a) ∧
        ∀ a (f : Dual ℝ Z), f (O.q (B a)) = F (fun j => f (D.qseq O z j a)) := by
  let _ := ExpChart.lieRing O.smooth
  let _ := ExpChart.lieAlgebra O.smooth
  let _ : LieModule.IsNilpotent H H := nilpotence C
  intro _ _ _ I h hn matchB
  let Y := Piece.standard (second_le I)
  let W := Piece.standard (third_le I)
  constructor
  · intro a
    have e := kill_second O.p O.kill I _ (matchB a).1
    rw [map_sub,sub_eq_zero] at e
    exact e.trans (D.unchanged O hS a)
  intro a f
  have hh := D.le_gaugemark O hS (h.rho_zero hS C₀.smooth hn Y O.p O.kill)
    (hn.project Y O.p O.kill) hP (h.solves hS C₀.smooth hn Y hP) (beta Y W) (O.q.comp W.s)
    (compatible Y W O.p O.q O.γ O.kill O.br) hc hz a f
  have kill : ∀ x ∈ third I, (f.comp O.q) x = 0 := kill_bracket (f.comp O.q) I (Mark.second I) (by
    intro x _ y hy
    change f (O.q (l.ad x y)) = 0
    rw [O.br,kill_second O.p O.kill I y hy,map_zero,map_zero])
  refine (matchB.limit hS C₀.smooth h hn Y W hP F a (f.comp O.q) kill).trans ?_
  apply affine_limit F correct
  simp only [map_add] at hh
  exact hh

end Change

end QINilpotent.PaperI.Mark
