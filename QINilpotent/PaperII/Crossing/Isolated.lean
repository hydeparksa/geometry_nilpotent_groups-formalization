module

public import QINilpotent.PaperII.Crossing.Packing

/-! Selecting an injective compact patch. A continuous map with
isolated fibres need not be locally injective, so we first remove
collisions at positive distance by compact projection. -/
@[expose] public section
namespace QINilpotent.PaperII.Crossing
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres Swept

variable {G Y L : Type*} [Group G] [MetricSpace G] [MeasurableSpace G] [BorelSpace G] {K : Set G}
    {μ : Measure G} [InnerRegular μ] [TopologicalSpace Y] [T2Space Y] {B : G → Y}
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]

omit [InnerRegular μ] [Group G] in
theorem collision (h : Continuous B) (k : IsCompact K) (U : Set G) :
    MeasurableSet {x ∈ K | ∃ y ∈ closure U ∩ K, B y = B x ∧ y ≠ x} := by
  let S (n : ℕ) := {q ∈ K ×ˢ (closure U ∩ K) |
    B q.2 = B q.1 ∧ 1 / (n+1 : ℝ) ≤ dist q.2 q.1}
  have c (n) : IsCompact (S n) := (k.prod (k.inter_left isClosed_closure)).inter_right
    ((isClosed_eq (h.comp continuous_snd) (h.comp continuous_fst)).inter
      (isClosed_le continuous_const (continuous_snd.dist continuous_fst)))
  have e : {x ∈ K | ∃ y ∈ closure U ∩ K, B y = B x ∧ y ≠ x} = ⋃ n, Prod.fst '' S n := by
    ext x
    constructor
    · rintro ⟨m,y,p,q,n⟩
      obtain ⟨j,l⟩ := exists_nat_one_div_lt (dist_pos.mpr n)
      exact mem_iUnion.mpr ⟨j,(x,y),⟨⟨m,p⟩,q,l.le⟩,rfl⟩
    intro w
    obtain ⟨n,⟨x,y⟩,⟨⟨m,p⟩,q,b⟩,rfl⟩ := mem_iUnion.mp w
    exact ⟨m,y,p,q,dist_pos.mp (lt_of_lt_of_le (by positivity) b)⟩
  rw [e]
  exact MeasurableSet.iUnion fun n => ((c n).image continuous_fst).measurableSet

theorem isolated (e : ExpChart G L) (h : Continuous B) (k : IsCompact K) (p : 0 < μ K)
    (u : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, B y = B x → y = x) :
    ∃ C ⊆ K, IsCompact C ∧ 0 < μ C ∧ InjOn B C := by
  have : Countable (domains e) := (domains_countable e).to_subtype
  let ok (A : domains e) (x : G) := x ∈ A.val ∧
    ¬ (x ∈ K ∧ ∃ y ∈ closure A.val ∩ K, B y = B x ∧ y ≠ x)
  have a : ∀ᵐ x ∂μ, x ∈ K → ∃ j, ok j x := by
    filter_upwards with x m
    obtain ⟨U,b,c,t⟩ := refine_domain e (u x m)
    exact ⟨⟨U,b⟩,c,fun ⟨_,_,y,r,s⟩ => s (t y.1 r)⟩
  obtain ⟨A,C,t,m,n,w⟩ := select p a (fun U => k.measurableSet.inter
    ((domain U.property).1.measurableSet.inter (collision h k U.val).compl))
  exact ⟨C,t,m,n,fun x b y d r => of_not_not fun z => (w y d).2
    ⟨t d,x,⟨subset_closure (w x b).1,t b⟩,r,z⟩⟩

end QINilpotent.PaperII.Crossing
