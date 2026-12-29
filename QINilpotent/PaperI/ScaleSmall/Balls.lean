module

public import QINilpotent.PaperI.ScaleSmall.Uniform

/-! Subadditive size functions on word balls and the uniform sublinear estimate. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff Pointwise

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} [CompleteSpace E] {f : G → E} {B : Set G}

def Small (B : Set G) (a : G → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ g ∈ B^n, a g ≤ ε * (n:ℝ)

theorem ball_bound {a : G → ℝ} (one : a 1 = 0) (mul : ∀ g k, a (g*k) ≤ a g + a k)
    {M : ℝ} (h : ∀ g ∈ B, a g ≤ M) :
    ∀ n : ℕ, ∀ g ∈ B^n, a g ≤ M * (n:ℝ) := by
  intro n
  induction n with
  | zero =>
    intro g hg
    rw [pow_zero,Set.mem_one] at hg
    simp [hg,one]
  | succ n ih =>
    intro g hg
    rw [pow_succ] at hg
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_mul.mp hg
    rw [Nat.cast_succ,mul_add,mul_one]
    exact (mul x y).trans (add_le_add (ih _ hx) (h y hy))

theorem small_of_affine {a : G → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ n : ℕ, ∀ g ∈ B^n, a g ≤ M + ε * n) :
    Small B a := by
  intro ε he
  obtain ⟨M,hM⟩ := h _ (half_pos he)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (M / (ε/2)))]
    with n hn g hg
  have hh := (div_le_iff₀ (half_pos he)).mp hn
  exact (hM n g hg).trans (by linarith)

def Additive (S : Action G E) (f : G → E) := ∀ g k, f (g*k) = f g + S.T g (f k)

omit [CompleteSpace E] in
theorem Additive.one (h : Additive S f) : f 1 = 0 := by
  have hh := h 1 1
  rw [one_mul,S.one] at hh
  exact (left_eq_add.mp hh)

theorem Additive.remainder (h : Additive S f) (M : Space S) {ε : ℝ}
    (hh : ∀ g ∈ B, ‖M.P (f g)‖ ≤ ε) :
    ∀ n : ℕ, ∀ g ∈ B^n, ‖M.P (f g)‖ ≤ ε * n := by
  apply ball_bound _ _ hh
  · rw [h.one,map_zero,norm_zero]
  · intro g k
    rw [h,map_add,M.comm,← S.norm g (M.P (f k))]
    exact norm_add_le _ _

end QINilpotent.PaperI.Scaling
