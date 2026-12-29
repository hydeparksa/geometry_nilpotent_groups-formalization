module

public import QINilpotent.PaperI.MovingPrefix.Continuity

/-! Read a power from right to left. At each step the random entry used next lies above all earlier output weights. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

variable {V Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)
    {K : Type*} [MeasurableSpace K] (σ : Measure K) (A : K → Module.End ℝ V)

variable [TopologicalSpace K]
variable {f σ A} {s t : WithTop ℚ} {u v : K → ℝ} {a b : ℝ}

variable [FiniteDimensional ℝ V] (c : ∀ x, Continuous (fun k => A k x))

variable [CompactSpace K] [BorelSpace K] [IsProbabilityMeasure σ] [Fintype ι]
    {J U : Module.End ℝ V} (proj : Projects f J) (tri : Triangular f U)

variable (mom : OrderMoments f σ A)
    (det : Raises f (changeBy J U 1)) (rand : ∀ᵐ k ∂σ, Raises f (changeBy J U (A k)))

omit [FiniteDimensional ℝ V] in
theorem Raises.expand {N : Module.End ℝ V} (h : Raises f N) (p : Dual ℝ V)
    (x : V) (n : ℕ) :
    p ((N^(n+1)) x) = ∑ j, row f j ((N^n) x) * p (N (f.e j)) := by
  rw [pow_succ',mul_apply_eq_comp]
  exact rows_expand f (p.comp N) (fun y hy => by rw [LinearMap.comp_apply,h.kill y hy,map_zero]) _

omit [FiniteDimensional ℝ V] [Fintype ι] in
theorem Raises.unreadable {N : Module.End ℝ V} (h : Raises f N) {p : Dual ℝ V}
    (hp : Readable f t p) {j : ι} (gt : t < f.w j) : p (N (f.e j)) = 0 := by
  rcases hp with rfl | ⟨i,rfl,le⟩
  · exact (not_top_lt gt).elim
  exact h.above _ _ (WithTop.coe_le_coe.mp (le.trans gt.le))

include c proj tri mom det rand

theorem OrderMoments.power_prefix (x : V) (n : ℕ) (p : Dual ℝ V) (hp : Readable f t p) :
    Prefix f σ A t (fun k => p ((changeBy J U (A k) ^ n) x)) (p ((changeBy J U 1 ^ n) x)) := by
  induction n generalizing p t with
  | zero =>
    simp only [pow_zero,one_apply_eq_self]
    exact Prefix.constant mom _ _
  | succ n ih =>
    let N (k : K) := changeBy J U (A k)
    let N₀ := changeBy J U 1
    let g (j : ι) (k : K) := row f j ((N k ^ n) x) * p (N k (f.e j))
    let d (j : ι) := row f j ((N₀ ^ n) x) * p (N₀ (f.e j))
    have step (j : ι) : Prefix f σ A t (g j) (d j) := by
      rcases le_or_gt (f.w j : WithTop ℚ) t with le | lt
      · exact (ih (row f j) (.inr ⟨j,rfl,le_rfl⟩ : Readable f (f.w j) _)).relative
          c proj tri j le_rfl le p hp
      · apply (Prefix.constant mom t 0).congr
        · exact ((row f j).continuous_of_finiteDimensional.comp (power_cont c J U x n)).mul
            (p.continuous_of_finiteDimensional.comp (J.continuous_of_finiteDimensional.comp
              ((U.continuous_of_finiteDimensional.comp (c _)).sub continuous_const)))
        · exact rand.mono fun k h => by
            change 0 = _ * p (changeBy J U (A k) (f.e j))
            rw [h.unreadable hp lt,mul_zero]
        · unfold d N₀
          rw [det.unreadable hp lt,mul_zero]
    exact (Prefix.sum c step).congr
      (p.continuous_of_finiteDimensional.comp (power_cont c J U x (n+1)))
      (rand.mono fun _ h => (h.expand p x n).symm) (det.expand p x n).symm

theorem OrderMoments.power_mean (x : V) (n : ℕ) (p : Dual ℝ V) :
    (∫ k, p ((changeBy J U (A k) ^ n) x) ∂σ) = p ((changeBy J U 1 ^ n) x) :=
  (mom.power_prefix c proj tri det rand x n p (t := ⊤) (.inl rfl)).value

end QINilpotent.PaperI.Moving
