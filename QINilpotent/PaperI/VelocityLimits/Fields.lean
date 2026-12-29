module

public import QINilpotent.PaperI.CoarseMetric.Isomorphism

/-! Convergence in all finite moments with a random limit. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {Ω E F I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {f g : I → Ω → E} {h : I → Ω → F}
    {l : Filter I} {m : Filter J} {a b : Ω → E} {d : Ω → F} {p : ℝ≥0∞}

structure Approaches (μ : Measure Ω) (l : Filter I) (f : I → Ω → E) (a : Ω → E) : Prop where
  target : HasMoments μ a
  error : MomentLimit μ l (fun i ω => f i ω - a ω) 0

namespace Approaches

theorem mem (s : Approaches μ l f a) : ∀ᶠ i in l, HasMoments μ (f i) := by
  filter_upwards [s.error.mem] with i hi
  simpa only [sub_add_cancel] using hi.add s.target

theorem dist (s : Approaches μ l f a) (hp : 1 ≤ p) (ht : p ≠ ∞) :
    Tendsto (fun i => lpNorm (fun ω => f i ω - a ω) p μ) l (𝓝 0) :=
  (MomentLimit.zero_iff.mp s.error).2 p hp ht

theorem norm (s : Approaches μ l f a) (hp : 1 ≤ p) (ht : p ≠ ∞) :
    Tendsto (fun i => lpNorm (f i) p μ) l (𝓝 (lpNorm a p μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ (s.dist hp ht)
  filter_upwards [s.mem] with i hi
  rw [Real.norm_eq_abs]
  exact MomentLimit.compare hi s.target hp ht

theorem congr (s : Approaches μ l f a) (eq : ∀ᶠ i in l, f i =ᵐ[μ] g i)
    (e : a =ᵐ[μ] b) : Approaches μ l g b := by
  refine ⟨s.target.congr e,s.error.congr ?_⟩
  filter_upwards [eq] with i hi
  filter_upwards [hi,e] with ω x y
  rw [x,y]

theorem comp (s : Approaches μ l f a) {u : J → I} (hu : Tendsto u m l) :
    Approaches μ m (fun j => f (u j)) a := ⟨s.target,s.error.comp hu⟩

end Approaches

end QINilpotent.PaperI.Scaling
