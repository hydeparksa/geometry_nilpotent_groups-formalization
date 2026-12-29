module

public import QINilpotent.PaperI.OrderedReader.Block
public import QINilpotent.PaperI.OrderedPaid.System

/-! The reader estimates on the physical images of an equal list.
Only the regular rows and the measured coordinates enter the descent. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Ordered
open Cuts Mark Scaling Powers Traces Transport
variable {U ι α : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] {F : Transport.Frame T ι}
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} {X : α → L}
    {u : Dual ℝ U → G → Hilbert μ} {m : α → U}
    (sys : Powers.System S e X m T u)
    {t s : ℝ}

structure Input (F : Transport.Frame T ι) (e : ExpChart G L) (X : α → L)
    (m : α → U) (u : Dual ℝ U → G → Hilbert μ) (t s : ℝ) : Prop where
  raw : RawRows e X u
  half : t < 1/2
  third : s < 1/3
  regular : ∀ a j, Ray e u (X a) (F.x j) t
  passive : ∀ a, m a ∈ radical T → ∀ j, Ray e u (X a) (F.x j) s
  line : ∀ a (l : Have F) {q w : ℝ}, 2/3 ≤ q → q ≤ 3/4 → w < 2*q-1 →
    Ray e u (X a) (F.x l) w → Ray e u (X a) (slot T (F.e l) (m a)) w →
    Ray e u (X a) (diagRead F l) q
  missing : ∀ a (l : Have F), m a = square F l → ∀ j k : Miss F,
    Ray e u (X a) (slot T (F.e j) (F.e k)) (1/2)

namespace Input

variable (b : Input F e X m u t s)

include sys b in
theorem distinguished (a : α) (l : Have F) (h : m a = square F l) (k : Axis F) :
    Ray e u (X a) (read F k) (1/2) :=
  block_mem (raySpace sys (X a) (1/2)) (fun j => (b.regular a j).raise b.half.le)
    (b.missing a l h) k

theorem read_local {A : FrameList F α} (sys : Powers.System S e X A.mark T u)
    (b : Input F e X A.mark u t s) (red : Reduced T)
    {w q : ℝ} (low : 2/3 ≤ q) (up : q ≤ 3/4) (lt : w < 2*q-1)
    (reg : ∀ a j, Ray e u (X a) (F.x j) w) (a : α) (l : Have F) :
    Ray e u (X a) (diagRead F l) q :=
  b.line a l low up lt (reg a _) (slot_mem (raySpace sys (X a) w) red A (reg a) l a)

include sys b in
theorem read_pure {r : ι} {A : PureList r α} (all : ∀ j, Available F j) (mark : A.mark F m)
    {w q : ℝ} (low : 2/3 ≤ q) (up : q ≤ 3/4) (lt : w < 2*q-1)
    (reg : ∀ a (j : Rest r), Ray e u (X a) (F.x j) w) (a : α) (l : Rest r) :
    Ray e u (X a) (diagRead F ⟨l,all _⟩) q :=
  b.line a ⟨l,all _⟩ low up lt (reg a l)
    (pure_slot_mem (raySpace sys (X a) w) all mark (reg a) l a)

end Input

end Ordered

end QINilpotent.PaperI
