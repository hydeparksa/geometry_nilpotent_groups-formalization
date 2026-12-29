module

public import QINilpotent.PaperI.AreaTruncation.Doubled

/-! The mixed stationary product is a truncated absolute sum plus a derivative of a square primitive. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure
open PaperII

variable {G L : Type*} [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G} {S : Action G (Hilbert μ)}
    {X : L} {a s : ℝ} {x y z w : Hilbert μ} {f : G → Hilbert μ}
    {p d q b : ℕ → Hilbert μ}

noncomputable def truncationTerm (y : Hilbert μ) (p d q b : ℕ → Hilbert μ) (n : ℕ) :=
  product (jump p n) (y - delay 0 b n) - product (delay 0 q n) (jump d n)

noncomputable def mixedTerm (p q : ℕ → Hilbert μ) (n : ℕ) :=
  product (jump p n) (delay 0 q n)

namespace ReturnWindow
variable (h : ReturnWindow e S X 2 1 x p d) (k : ReturnWindow e S X 2 1 y q b)
include h k

theorem absolute : Absolute (truncationTerm y p d q b) :=
  (Absolute.opposite h.increment k.previous_error h.jump_all
    (fun n => (show All y from k.velocity.all).sub (k.previous_diff n))).sub
      (Absolute.opposite k.previous h.diff_increment k.previous_all h.jump_diff)

theorem mixed_square : Squares (twice (prefixSum (mixedTerm p q))) :=
  prefix_product h.increment k.previous h.jump_all k.previous_all

variable [IsProbabilityMeasure μ] [IsTopologicalGroup G] (P : Spatial S) (hs : S.Strong)
include P hs

theorem mixed_line (n : ℕ) :
    HasLine e S X (mixedTerm p q n)
      (product (jump p n) y - truncationTerm y p d q b n) := by
  rw [truncationTerm,product_sub (h.jump_all n) k.velocity.all (k.previous_diff n),
    product_comm (delay 0 q n) (jump d n),sub_sub_eq_add_sub,add_comm,
    add_sub_assoc,sub_sub_cancel]
  exact (h.jump_line n).product P hs (k.previous_line n) (h.jump_all n) (h.jump_diff n)
    (k.previous_all n) (k.previous_diff n)

theorem mixed_prefix (n : ℕ) :
    HasLine e S X (prefixSum (mixedTerm p q) n)
      (product (p n) y - prefixSum (truncationTerm y p d q b) n) := by
  have hh := HasLine.sum (u := mixedTerm p q)
    (v := fun j => product (jump p j) y - truncationTerm y p d q b j) (Finset.range (n+1))
    (fun j _ => h.mixed_line k P hs j)
  rw [Finset.sum_sub_distrib,← product_sum _ h.jump_all k.velocity.all,
    show (∑ j ∈ Finset.range (n+1), jump p j) = p n from prefix_jump p n] at hh
  exact hh

end ReturnWindow

end QINilpotent.PaperI.Areas
