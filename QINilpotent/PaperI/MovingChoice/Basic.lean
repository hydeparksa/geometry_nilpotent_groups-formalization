module

public import QINilpotent.PaperI.HullMeasure.Ergodic

/-! Measurable choices in a closed relation on compact spaces. First choose points within a dyadic error of a witness. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull.Decomposition
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open TopologicalSpace Metric

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
    {S : Set (X × Y)}

structure Near (S : Set (X × Y)) (ε : ℝ) where
  pick : X → Y
  meas : Measurable pick
  hit : ∀ x, ∃ y, (x,y) ∈ S ∧ dist y (pick x) ≤ ε

omit [MeasurableSpace X] [BorelSpace X] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem hit_closed (hs : IsClosed S) (y : Y) (ε : ℝ) :
    IsClosed {x | ∃ z, (x,z) ∈ S ∧ dist z y ≤ ε} := by
  let A := S ∩ Prod.snd ⁻¹' closedBall y ε
  have hc : IsClosed A := hs.inter (isClosed_closedBall.preimage continuous_snd)
  have he : {x | ∃ z, (x,z) ∈ S ∧ dist z y ≤ ε} = Prod.fst '' A := by
    ext x
    constructor
    · rintro ⟨z,hz,hzy⟩
      exact ⟨(x,z),⟨hz,hzy⟩,rfl⟩
    · rintro ⟨⟨a,z⟩,⟨hz,hzy⟩,rfl⟩
      exact ⟨z,hz,hzy⟩
  rw [he]
  exact (hc.isCompact.image continuous_fst).isClosed

omit [BorelSpace Y] in
theorem near_start (hs : IsClosed S) (full : ∀ x, ∃ y, (x,y) ∈ S) :
    Nonempty (Near S 1) := by
  classical
  let p (x : X) (j : ℕ) := ∃ y, (x,y) ∈ S ∧ dist y (denseSeq Y j) ≤ 1
  have hp (x : X) : ∃ j, p x j := by
    obtain ⟨y,hy⟩ := full x
    obtain ⟨j,hj⟩ := (denseRange_denseSeq Y).exists_dist_lt y zero_lt_one
    exact ⟨j,y,hy,hj.le⟩
  have hm := measurable_find hp (fun j => (hit_closed hs _ _).measurableSet)
  exact ⟨⟨_,(measurable_of_countable (denseSeq Y)).comp hm,fun x => Nat.find_spec (hp x)⟩⟩

theorem near_refine (hs : IsClosed S) {ε δ : ℝ} (p : Near S ε) (hδ : 0 < δ) :
    ∃ q : Near S δ, ∀ x, dist (p.pick x) (q.pick x) ≤ ε+δ := by
  classical
  let test (x : X) (j : ℕ) := (∃ y, (x,y) ∈ S ∧ dist y (denseSeq Y j) ≤ δ) ∧
    dist (p.pick x) (denseSeq Y j) ≤ ε+δ
  have hp (x : X) : ∃ j, test x j := by
    obtain ⟨y,hy,le⟩ := p.hit x
    obtain ⟨j,hj⟩ := (denseRange_denseSeq Y).exists_dist_lt y hδ
    rw [dist_comm] at le
    exact ⟨j,⟨y,hy,hj.le⟩,(dist_triangle _ y _).trans (add_le_add le hj.le)⟩
  have hm := measurable_find hp (fun j => (hit_closed hs _ _).measurableSet.inter
    (measurableSet_le (p.meas.dist measurable_const) measurable_const))
  exact ⟨⟨_,(measurable_of_countable (denseSeq Y)).comp hm,fun x => (Nat.find_spec (hp x)).1⟩,
    fun x => (Nat.find_spec (hp x)).2⟩

end QINilpotent.PaperI.Hull.Decomposition
