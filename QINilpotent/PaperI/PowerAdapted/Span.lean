module

public import QINilpotent.PaperI.PowerAdapted.Rays

/-! From a spanning system of ray powers to the intrinsic power on the entire subgroup. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

variable {G : Type*} [Group G] {D J : Subgroup G} {w : G → ℝ≥0∞ → ℝ}
    (l : Length D w) {a : ℝ}
variable [TopologicalSpace G] [IsTopologicalGroup G] {L : Type*}
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {N : Submodule ℝ L} (m : e.matches D N)
    {c : ℕ} (C : CentralFiltration e c)

include l m C in
theorem intrinsic_span {ι : Type*} {X : ι → L} (ha : 0 ≤ a)
    (hx : ∀ j, X j ∈ N) (span : N ≤ Submodule.span ℝ (range X))
    (p : ∀ j, RayPower e w (X j) a) : PowerOn D w a := by
  refine l.intrinsic (C := C) m ha fun y hy => ?_
  have h : Families.Lines e (within l a) (fun t : ℝ => t • y) := by
    refine Submodule.span_induction (p := fun v _ =>
      Families.Lines e (within l a) (fun t : ℝ => t • v)) ?_ ?_ ?_ ?_ (span hy)
    · rintro _ ⟨j,rfl⟩
      exact within_lines l m (hx j) (p j)
    · intro r
      simpa only [smul_zero,e.zero,← Pi.one_def] using (within l a).one_mem
    · intro v z _ _ hv hz
      simpa only [Pi.add_def,smul_add] using hv.add C hz
    · intro b v _ hv
      have he : (fun t : ℝ => t • b • v) = b • (fun t : ℝ => t • v) :=
        funext fun _ => smul_comm _ _ _
      rw [he]
      exact hv.smul b
  exact h.one.2

include l in
omit [IsTopologicalGroup G] [TopologicalSpace G] in
theorem sub_length (le : J ≤ D) : Length J w where
  one p hp ht := l.one p hp ht
  inv _ hg p hp ht := l.inv (le hg) p hp ht
  mul _ hg _ hk p hp ht := l.mul (le hg) (le hk) p hp ht

end QINilpotent.PaperI.Powers
