module

public import QINilpotent.PaperI.CycleWindow.Window

/-! Projected differences on adjacent scales and the error for a fixed cut. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {S : Action G (Hilbert μ)}
variable {R : FourthAction S} {X : Set L} {α : L →ₗ[ℝ] Fourth μ}
namespace Window
variable (W : Window R e α X) {P : ℕ → Space S}
    (p : ℕ → Hilbert μ) (hp : ∀ j v, S.HasD e v (p j) ((P j).P (embed (α v))))

noncomputable def test (M : Space S) (n : ℕ) := M.P (embed (W.u n))
noncomputable def deriv (M : Space S) (n : ℕ) :=
  M.P.toLinearMap.comp (embed.toLinearMap.comp (W.d n))

omit [IsTopologicalGroup G]

theorem test_graph (M : Space S) (n : ℕ) : S.Graph e (W.test M n) (W.deriv M n) :=
  fun v => ((W.graph n v).lift).proj M

theorem test_bound (M : Space S) (n : ℕ) : ‖W.test M n‖ ≤ 2^n * W.A n :=
  (M.W.norm_starProjection_apply_le _).trans (W.size₂ n)

theorem deriv_bound (M : Space S) (n : ℕ) {v : L} (hv : v ∈ X) :
    ‖W.deriv M n v - M.P (embed (α v))‖ ≤ W.A n / (2^n)^2 := by
  change ‖M.P (embed (W.d n v)) - _‖ ≤ _
  rw [norm_sub_rev,← map_sub,← map_sub]
  exact (M.W.norm_starProjection_apply_le _).trans (W.rem₂ n v hv)

theorem test_adj (M : Space S) (n : ℕ) :
    ‖W.test M (n+1) - W.test M n‖ ≤ 2^n * W.adjacent n := by
  refine (norm_sub_le _ _).trans ((add_le_add (W.test_bound M _) (W.test_bound M _)).trans ?_)
  rw [adjacent,pow_succ]
  exact le_of_eq (by ring)

theorem deriv_adj (M : Space S) (n : ℕ) {v : L} (hv : v ∈ X) :
    ‖W.deriv M (n+1) v - W.deriv M n v‖ ≤ W.adjacent n / (2^n)^2 := by
  have he := norm_sub_le_of_le (W.deriv_bound M (n+1) hv) (W.deriv_bound M n hv)
  rw [sub_sub_sub_cancel_right] at he
  refine he.trans ?_
  rw [adjacent,add_div,add_comm]
  apply add_le_add le_rfl
  have ha := W.A_nonneg (n+1)
  apply div_le_div₀ (by positivity) (by linarith) (by positivity)
  gcongr <;> norm_num

theorem test_p (M : Space S) (n : ℕ) (u : Hilbert μ) :
    ‖W.test M n - u‖ ≤ 2^n * (W.A n + ‖u‖ / 2^n) := by
  rw [mul_add,mul_div_cancel₀ _ (by positivity : (2:ℝ)^n ≠ 0)]
  exact (norm_sub_le _ _).trans (add_le_add_left (W.test_bound M n) _)

end Window

end QINilpotent.PaperI.Mark
