module

public import QINilpotent.PaperII.Jumps.Finite

/-! Each active sheet supplies exactly one event. The disjointness
in the source ensures that the points are distinct, while the
separation on a sheet makes the list exhaustive. -/
@[expose] public section
namespace QINilpotent.PaperII.Jumps
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres Counts Crossing Swept

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] {μ : Measure G}
    {x : G} {v : V} {s U W : Set G} {a b f g : G → ℝ} {Y : G → V}
    {k l : ℝ≥0} {p : ℕ → G → ℝ}
    {K : Set G} {r t u : ℝ} {w : G} {C : ℝ≥0}
    {S : Set G} {d ε : ℝ} {τ : G → ℝ}
variable {ι : Type*} {B : ι → Set G}
    {q : ∀ j, Sheet H F f v (B j)} {R : ι → ℝ} {ρ : G → ℝ}

theorem Good.events (g : Good q w t)
    (z : ∀ j, Constant μ F ρ (q j).source (q j).target (R j)) :
    ∃ E : active H.horizontal v F f B w t → Event H.horizontal v F f w t μ ρ,
      ∀ j, (E j).x ∈ B j.val ∧ sign (E j).d * (E j).a = (q j.val).orientation * R j.val := by
  refine Classical.axiomOfChoice
    (r := fun (j : active H.horizontal v F f B w t) (u : Event H.horizontal v F f w t μ ρ) =>
      u.x ∈ B j.val ∧ sign u.d * u.a = (q j.val).orientation * R j.val) ?_
  intro j
  obtain ⟨x,m,r,p,b⟩ := mem_tube.mp j.property
  exact ⟨⟨x,r,_,_,_,_,(q j.val).window,(q j.val).fits _ m,p,b,(q j.val).trace _ m,
    g.regular _ m p b,z j.val⟩,m,congrArg (· * R j.val) ((q j.val).sign_eq _ m)⟩

variable {E : active H.horizontal v F f B w t → Event H.horizontal v F f w t μ ρ}

theorem distinct (ds : Pairwise (Function.onFun Disjoint B)) (h : ∀ j, (E j).x ∈ B j.val) :
    Function.Injective fun j => (E j).x := by
  intro i j e
  change (E i).x = (E j).x at e
  apply Subtype.ext
  exact by_contra fun n => Set.disjoint_left.mp (ds n) (h i) (e.symm ▸ h j)

theorem Good.exhaustive (g : Good q w t) (h : ∀ j, (E j).x ∈ B j.val)
    (x : G) (r : ℝ) (p : F x = path H.horizontal w v r) (b : f x = t) :
    ∃ j, (E j).s = r ∧ x = (E j).x := by
  obtain ⟨j,m⟩ := g.2.1 x r p b
  let i : active H.horizontal v F f B w t := ⟨j,mem_tube.mpr ⟨x,m,r,p,b⟩⟩
  have a : (E i).s = r := by
    refine sub_eq_zero.mp ((q j).separates (g.2.2 _ i.property) x m _ (h i) _ ?_
      ((E i).level.trans b.symm))
    rw [p,(E i).place,line_add,add_sub_cancel]
  exact ⟨i,a,(q j).inj m (h i) (by rw [p,(E i).place,a])⟩

theorem Good.active_finite (g : Good q w t) (c : Coordinate H.horizontal v τ)
    (u : Continuous F) (b : Continuous f) (k : HasCompactSupport f)
    (h : Function.Injective fun j => (E j).x) :
    Finite (active H.horizontal v F f B w t) := by
  let T := tsupport f ∩ (mixed H.horizontal v τ F f) ⁻¹' {(base H.horizontal v τ w,t)}
  have : Finite T := (g.finite c u b k).to_subtype
  have p (j) : (E j).x ∈ T := by
    refine ⟨subset_tsupport f (fun e => g.1 ((E j).level.symm.trans e)),?_⟩
    simp [Crossing.mixed,(E j).place,c.same,(E j).level]
  exact Finite.of_injective (fun j => (⟨(E j).x,p j⟩ : T))
    (fun _ _ e => h (congrArg Subtype.val e))

end QINilpotent.PaperII.Jumps
