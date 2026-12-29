module

public import QINilpotent.PaperII.Jumps.Cancellation

/-! The fibre of the mixed map at a good level is compact and
discrete. This gives finiteness without a uniform bound on the
number of crossings. -/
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
    (q : ∀ j, Sheet H F f v (B j)) {R : ι → ℝ}

theorem compact_discrete {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y]
    {K : Set X} {P : X → Y} {y : Y} (k : IsCompact K) (u : Continuous P)
    (h : ∀ x ∈ K, P x = y → ∀ᶠ z in 𝓝 x, P z = P x → z = x) :
    (K ∩ P ⁻¹' {y}).Finite := by
  apply (k.inter_right (isClosed_singleton.preimage u)).finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  rintro x ⟨m,e⟩
  have a : P x = y := e
  obtain ⟨U,j,o,b⟩ := _root_.mem_nhds_iff.mp (h x m a)
  refine ⟨U,o,Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨b,m,e⟩)⟩
  rintro z ⟨c,_,d⟩
  exact j c ((show P z = y from d).trans a.symm)

def active (P : Horizontal e D V) (v : V) (F : G → G) (f : G → ℝ)
    (B : ι → Set G) (w : G) (t : ℝ) : Set ι := {j | (w,t) ∈ tube P v F f (B j)}

def Good (w : G) (t : ℝ) : Prop :=
  t ≠ 0 ∧ (∀ x r, F x = path H.horizontal w v r → f x = t → ∃ j, x ∈ B j) ∧
    ∀ j ∈ active H.horizontal v F f B w t, (q j).orientation ≠ 0

variable {q}

theorem Good.regular (g : Good q w t) (j : ι) (m : x ∈ B j)
    (p : F x = path H.horizontal w v r) (b : f x = t) :
    speed H F f v x ≠ 0 := by
  have n := g.2.2 j (mem_tube.mpr ⟨x,m,r,p,b⟩)
  exact fun e => n (((q j).sign_eq x m).symm.trans (Crossing.sign_zero.mpr e))

theorem Good.finite (g : Good q w t) (c : Coordinate H.horizontal v τ)
    (u : Continuous F) (b : Continuous f) (k : HasCompactSupport f) :
    (tsupport f ∩ (mixed H.horizontal v τ F f) ⁻¹' {(base H.horizontal v τ w,t)}).Finite := by
  apply compact_discrete k.isCompact (c.mixed_cont u b)
  intro x _ h
  obtain ⟨m,e⟩ := Prod.mk.inj h
  have z := same_line m
  obtain ⟨j,l⟩ := g.2.1 x _ z e
  exact fibre c u ((q j).fits x l) (q j).window.source ((q j).trace x l)
    (g.regular j l z e)

end QINilpotent.PaperII.Jumps
