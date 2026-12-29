module

public import QINilpotent.PaperI.ThresholdContact.Area

/-! In dimension two a single nonzero primitive row forces every area marking to converge to the same value. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


namespace Threshold
namespace Contact
open Cuts Mark Examples.Heis
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {S : Action H E} {α : V →ₗ[ℝ] Values Plane E} (B : V →ₗ[ℝ] ℝ)
    {M : Space S} {p : Values Plane E} (h : Plain e M α p)

def Agrees (S : Action H E) (α : V →ₗ[ℝ] Values Plane E) (B : V →ₗ[ℝ] ℝ) :=
  ∃ x : V → ℝ, ∀ (P : ℕ → Space S), Common e P →
    ∀ z : ℕ → Values Plane E, (∀ j, Plain e (P j) α (z j)) →
      ∀ a, Tendsto (fun j => marking B O.γ (z j) α a) atTop (𝓝 (x a))

variable {l : Dual ℝ Plane} {u : E} (primitive : ∀ a, S.HasD e a u (α a l))
include primitive

theorem with_row (f : Dual ℝ Plane) {r : ℝ} (hr : r ≠ 0)
    (formula : ∀ {M : Space S} {p}, Plain e M α p → ∀ a,
      ⟪p l,α a f⟫ = r * (marking B O.γ p α a - B a)) :
    Agrees S α B := by
  refine ⟨fun a => ⟪u - (Space.fixed S ⊤).P u,α a f⟫ / r + B a,fun P hp z hz a => ?_⟩
  have ht := (((hp.strong u).inner (tendsto_const_nhds (x := α a f))).div_const r).add_const (B a)
  refine ht.congr' (Eventually.of_forall fun j => ?_)
  have eq : (P j).P u = z j l := Action.free_unique (hp.cut j).free
    ((P j).mem _) (hz j l).1 _ (fun t => (primitive t).proj _) (hz j l).2
  rw [eq,formula (hz j),mul_div_cancel_left₀ _ hr,sub_add_cancel]

theorem agrees (ne : l ≠ 0) : Agrees S α B := by
  by_cases left : l (1,0) = 0
  · have right : l (0,1) ≠ 0 := by
      intro h
      exact ne ((row l).trans (by rw [left,h,zero_smul,zero_smul,add_zero]))
    exact with_row B primitive π₁ (neg_ne_zero.mpr right) fun h a => second B h a l
  exact with_row B primitive π₂ left fun h a => first B h a l

theorem no_primitive (different : ¬Agrees S α B) : l = 0 :=
  by_contra fun ne => different (agrees B primitive ne)

end Contact

end Threshold

end QINilpotent.PaperI
