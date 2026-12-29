module

public import QINilpotent.PaperI.MarkGauge.Compare
public import QINilpotent.Common.DexpThree

/-! The second component of the logarithmic gauge formula, including the sign of the half bracket. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology PaperII.Weak
open scoped RealInnerProductSpace

variable {H N V Z : Type*} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {l : ExpChart N H} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (law : smoothLaw l)

noncomputable def gauge (l : ExpChart N H) (b db θ : H) :=
  l.Ad (l.exp (-b)) θ + l.dexp b db

include law in
theorem gauge_two (p : H →ₗ[ℝ] Z) (kill : ∀ a b c, p (l.ad a (l.ad b c)) = 0)
    (b db θ : H) :
    p (gauge l b db θ) =
      p θ + p db - p (l.ad b θ) - (1/2 : ℝ) • p (l.ad b db) := by
  let q := p.toContinuousLinearMap
  have hh (a b c d : H) : q (l.ad a (l.ad b (l.ad c d))) = 0 := kill _ _ _
  have ha := ExpChart.Ad_three law q hh b θ (-1)
  have hd := ExpChart.dexp_three law q hh b db
  change q (gauge l b db θ) =
    q θ + q db - q (l.ad b θ) - (1/2 : ℝ) • q (l.ad b db)
  rw [gauge,map_add,← neg_one_smul ℝ b,ha,hd]
  rw [show q (l.ad b (l.ad b θ)) = 0 from kill _ _ _,
    show q (l.ad b (l.ad b db)) = 0 from kill _ _ _,smul_zero,smul_zero,neg_one_smul]
  abel

include law in
theorem gauge_one (p : H →ₗ[ℝ] Z) (kill : ∀ a b, p (l.ad a b) = 0)
    (b db θ : H) : p (gauge l b db θ) = p θ + p db := by
  rw [gauge_two law p (fun _ _ _ => kill _ _),kill,kill,smul_zero,sub_zero,sub_zero]

include law in
theorem gauge_projection (p : H →ₗ[ℝ] V) (q : H →ₗ[ℝ] Z)
    (γ : V →ₗ[ℝ] V →ₗ[ℝ] Z) (kill : ∀ a b, p (l.ad a b) = 0)
    (br : ∀ a b, q (l.ad a b) = γ (p a) (p b)) (b db θ : H) :
    q (gauge l b db θ) =
      q θ + q db - γ (p b) (p θ) - (1/2 : ℝ) • γ (p b) (p db) := by
  rw [gauge_two law q (fun a b c => by rw [br,kill,map_zero]),br,br]

end QINilpotent.PaperI.Mark
