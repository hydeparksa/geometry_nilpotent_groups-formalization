module

public import QINilpotent.PaperI.MovingChoice.Basic

/-! Geometric refinements converge to a measurable section. A prescribed fallback applies off the projection. -/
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

theorem compact_choice (hs : IsClosed S) (full : ∀ x, ∃ y, (x,y) ∈ S) :
    ∃ f : X → Y, Measurable f ∧ ∀ x, (x,f x) ∈ S := by
  let e (n : ℕ) := (1/2:ℝ)^n
  have he (n : ℕ) : 0 < e n := by unfold e; positivity
  have h₀ : Nonempty (Near S (e 0)) := by simpa [e] using near_start hs full
  let a : ∀ n : ℕ, Near S (e n) :=
    Nat.rec (motive := fun n => Near S (e n)) h₀.some
      (fun n p => (near_refine hs p (he (n+1))).choose)
  have step (x : X) (n : ℕ) : dist ((a n).pick x) ((a (n+1)).pick x) ≤ 2 * e n := by
    refine ((near_refine hs (a n) (he (n+1))).choose_spec x).trans ?_
    have h := he n
    unfold e at *
    rw [pow_succ]
    linarith
  choose f hf using fun x => cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1/2) 2 (by norm_num) (step x))
  refine ⟨f,measurable_of_tendsto_metrizable (f := fun n => (a n).pick)
    (fun n => (a n).meas) (tendsto_pi_nhds.mpr hf),fun x => ?_⟩
  choose y hy hd using fun n => (a n).hit x
  have lim : Tendsto e atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h := tendsto_of_tendsto_of_dist (f₂ := y) (hf x)
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_comm _ _).le.trans (hd n)) lim)
  exact hs.mem_of_tendsto (tendsto_const_nhds.prodMk_nhds h) (Eventually.of_forall hy)

theorem compact_choice_partial (hs : IsClosed S) {g : X → Y} (hg : Measurable g) :
    ∃ f : X → Y, Measurable f ∧ ∀ x, (x,f x) ∈ S ∨
      (f x = g x ∧ ¬∃ y, (x,y) ∈ S) := by
  classical
  let A := Prod.fst '' S
  have ha : IsClosed A := (hs.isCompact.image continuous_fst).isClosed
  have : CompactSpace A := isCompact_iff_compactSpace.mp ha.isCompact
  let S' := (fun z : A × Y => (z.1.val,z.2)) ⁻¹' S
  have h' : IsClosed S' :=
    hs.preimage ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
  have sub : ∀ x : A, ∃ y, (x,y) ∈ S' := by
    rintro ⟨_,⟨⟨x,y⟩,hxy,rfl⟩⟩
    exact ⟨y,hxy⟩
  obtain ⟨f,hf,hit⟩ := compact_choice h' sub
  let h (x : X) := if hx : x ∈ A then f ⟨x,hx⟩ else g x
  refine ⟨h,hf.dite (hg.comp (measurable_subtypeVal (p := fun x => x ∈ Aᶜ)))
    ha.measurableSet,fun x => ?_⟩
  unfold h
  split
  · rename_i hx
    exact Or.inl (hit ⟨x,hx⟩)
  · rename_i hn
    exact Or.inr ⟨rfl,fun ⟨y,hy⟩ => hn ⟨(x,y),hy,rfl⟩⟩

end QINilpotent.PaperI.Hull.Decomposition
