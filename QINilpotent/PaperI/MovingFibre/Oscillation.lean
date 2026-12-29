module

public import QINilpotent.PaperI.MovingFibre.Increment

/-! Power saving on the fibres of the retraction, uniformly on each prescribed compact set. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

theorem power_word {X : Type*} [Group X] (g : X → ℝ) (A : X →* X)
    {K : Set X} {D : ℝ} (h : ∀ x z, z ∈ K → |g (x * A z) - g x| ≤ D)
    (N : ℕ) (x z : X) (hz : z ∈ K^N) : |g (x * A z) - g x| ≤ N*D := by
  induction N generalizing z with
  | zero =>
    rw [pow_zero] at hz
    rw [show z = 1 from hz,map_one,mul_one,sub_self,abs_zero,Nat.cast_zero,zero_mul]
  | succ N ih =>
    rw [pow_succ] at hz
    obtain ⟨y,hy,z,hz,rfl⟩ := hz
    rw [map_mul,← mul_assoc,Nat.cast_succ,add_mul,one_mul,add_comm]
    exact (abs_sub_le _ (g (x * A y)) _).trans (add_le_add (h _ _ hz) (ih y hy))

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} (W : Free.Model V n) (b : Basis ι ℝ V) (j : ι)

variable [Fintype ι]

theorem oscillation {ν B : ℝ} (hp : 0 < ν) (hn : ν < 1) (hB : 0 ≤ B)
    (K : ℝ≥0) {E : Set W.G} (hE : IsCompact E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : W.G → ℝ} {a : ℝ}, LipschitzWith K f → Slow W b j f a ν B →
    ∀ r : ℝ, 1 ≤ r → ∀ x y, y ∈ E →
      |adjusted W b j f a (x * W.D.δ r y) -
        adjusted W b j f a (x * W.D.δ r (retract W b j 0 y))| ≤ C * r^(1-gain n ν) := by
  obtain ⟨N,hN⟩ := expand_steps W b j hE
  obtain ⟨C,hC,h⟩ := expanded_step W b j hp hn hB K
  refine ⟨N*C,by positivity,?_⟩
  intro f a lip slow r hr x y hy
  obtain ⟨z,hz,eq⟩ := hN (zero_lt_one.trans_le hr) (Real.one_le_rpow hr
    (gain_pos n hp).le) y hy
  have est := power_word _ _ (h lip slow r hr) N (x * W.D.δ r (retract W b j 0 y)) z hz
  rw [mul_assoc,eq,← mul_assoc (N:ℝ)] at est
  exact est

end QINilpotent.PaperI.Moving
