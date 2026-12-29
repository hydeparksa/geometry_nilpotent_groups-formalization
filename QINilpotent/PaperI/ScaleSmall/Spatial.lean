module

public import QINilpotent.PaperI.ScaleSmall.Upgrade

/-! The spatial realisation of an orthogonal action and the finite moments of its vectors. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff Pointwise

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : Type*} [Group G] {S : Action G (Hilbert μ)}

structure Spatial (S : Action G (Hilbert μ)) where
  shift : G → Ω → Ω
  mp : ∀ g, MeasurePreserving (shift g) μ μ
  apply : ∀ g x, (S.T g x : Ω → ℝ) =ᵐ[μ] x ∘ shift g

def All (x : Hilbert μ) := ∀ p : ENNReal, p ≠ ⊤ → MemLp x p μ

noncomputable def size (p : ENNReal) (x : Hilbert μ) := lpNorm x p μ

theorem size_two (x : Hilbert μ) : size 2 x = ‖x‖ := (Lp.norm_def x).symm

theorem positive (p : ENNReal) (x : Hilbert μ) : 0 ≤ size p x := lpNorm_nonneg

theorem zero (p : ENNReal) : size p (0 : Hilbert μ) = 0 := by
  rw [size,← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_zero ℝ 2 μ),toReal_eLpNorm,lpNorm_zero]

variable (T : Spatial S) {x y : Hilbert μ} {p : ENNReal}

theorem All.add (hx : All x) (hy : All y) : All (x+y) :=
  fun _ hp => (memLp_congr_ae (Lp.coeFn_add _ _)).mpr ((hx _ hp).add (hy _ hp))

theorem All.sub (hx : All x) (hy : All y) : All (x-y) :=
  fun _ hp => (memLp_congr_ae (Lp.coeFn_sub _ _)).mpr ((hx _ hp).sub (hy _ hp))

theorem size_add (hx : All x) (hp : 1 ≤ p) (ht : p ≠ ⊤) (y : Hilbert μ) :
    size p (x+y) ≤ size p x + size p y := by
  rw [size,← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_add _ _)]
  exact lpNorm_add_le (hx _ ht) hp

theorem size_sub (hx : All x) (hp : 1 ≤ p) (ht : p ≠ ⊤) (y : Hilbert μ) :
    size p (x-y) ≤ size p x + size p y := by
  rw [size,← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_sub _ _)]
  exact lpNorm_sub_le (hx _ ht) hp

include T in
theorem Spatial.size_eq (g : G) (x : Hilbert μ) (p : ENNReal) : size p (S.T g x) = size p x := by
  rw [size,← toReal_eLpNorm,eLpNorm_congr_ae (T.apply g x),
    eLpNorm_comp_measurePreserving (Lp.memLp x).aestronglyMeasurable (T.mp _)]
  rfl

include T in
theorem Spatial.all (g : G) (hx : All x) : All (S.T g x) :=
  fun _ hp => (memLp_congr_ae (T.apply g x)).mpr ((hx _ hp).comp_measurePreserving (T.mp g))

end QINilpotent.PaperI.Scaling
