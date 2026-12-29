module

public import QINilpotent.PaperI.ScaleMoments.Norm

/-! Convergence to a deterministic point in each finite moment, along an arbitrary filter. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {Ω E F I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {f g : I → Ω → E} {h : I → Ω → F}
    {l : Filter I} {m : Filter J} {a b : E} {d : F} {p : ℝ≥0∞}

structure MomentLimit (μ : Measure Ω) (l : Filter I) (f : I → Ω → E) (a : E) : Prop where
  mem : ∀ᶠ i in l, HasMoments μ (f i)
  dist : ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ →
    Tendsto (fun i => lpNorm (fun ω => f i ω - a) p μ) l (𝓝 0)

namespace MomentLimit

theorem comp (s : MomentLimit μ l f a) {u : J → I} (hu : Tendsto u m l) :
    MomentLimit μ m (fun j => f (u j)) a :=
  ⟨hu.eventually s.mem,fun _ hp ht => (s.dist _ hp ht).comp hu⟩

theorem congr (s : MomentLimit μ l f a) (eq : ∀ᶠ i in l, f i =ᵐ[μ] g i) :
    MomentLimit μ l g a := by
  refine ⟨(s.mem.and eq).mono fun _ h => h.1.congr h.2,fun p hp ht => ?_⟩
  apply (s.dist p hp ht).congr'
  filter_upwards [eq] with i hi
  exact lp_ae p (hi.mono fun _ h => congrArg (· - a) h)

variable [IsProbabilityMeasure μ]

theorem shift (s : MomentLimit μ l f a) {σ : I → Ω → Ω}
    (hσ : ∀ i, MeasurePreserving (σ i) μ μ) :
    MomentLimit μ l (fun i ω => f i (σ i ω)) a := by
  refine ⟨s.mem.mono (fun i h => h.shift (hσ i)),fun p hp ht => ?_⟩
  apply (s.dist p hp ht).congr'
  filter_upwards [s.mem] with i hi
  exact (lp_shift p (hi.sub (.const a)) (hσ i)).symm

theorem deterministic {v : I → E} (s : Tendsto v l (𝓝 a)) :
    MomentLimit μ l (fun i _ => v i) a := by
  refine ⟨Eventually.of_forall (fun _ => .const _),fun p hp _ => ?_⟩
  simp only [lp_const (μ := μ) hp]
  exact tendsto_iff_norm_sub_tendsto_zero.mp s

theorem const (a : E) : MomentLimit μ l (fun _ _ => a) a := deterministic tendsto_const_nhds

omit [IsProbabilityMeasure μ] in
theorem zero_iff : MomentLimit μ l f 0 ↔ (∀ᶠ i in l, HasMoments μ (f i)) ∧
    ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ → Tendsto (fun i => lpNorm (f i) p μ) l (𝓝 0) := by
  constructor
  · intro s
    exact ⟨s.mem,by simpa only [sub_zero] using s.dist⟩
  · rintro ⟨h,t⟩
    exact ⟨h,by simpa only [sub_zero] using t⟩

end MomentLimit

end QINilpotent.PaperI.Scaling
