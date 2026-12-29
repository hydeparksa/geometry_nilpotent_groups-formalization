module

public import QINilpotent.PaperII.Polynomial.Multiplier

/-! A local equality of functionals gives equality on arbitrary
compactly supported tests. A finite family of cutoffs suffices. -/
@[expose] public section
namespace QINilpotent.PaperII.Weak
open Module MeasureTheory Measure Filter Topology Set Metric
open scoped ContDiff

variable {G L : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {Ω : Set G}
    [FiniteDimensional ℝ L] {F H : Functional e Ω}

theorem cutoff {a : L} {U : Set L} (h : U ∈ 𝓝 a) :
    ∃ (f : L → ℝ), ContDiff ℝ ∞ f ∧ tsupport f ⊆ U ∧ f =ᶠ[𝓝 a] 1 := by
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp h
  let f : ContDiffBump a := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  exact ⟨f,f.contDiff,by rw [f.tsupport_eq]; exact hb,f.eventuallyEq_one⟩

omit [FiniteDimensional ℝ L] in
theorem cutoff_rem {p : L → ℝ} (hp : ContDiff ℝ ∞ p) (φ : Test e Ω) :
    tsupport (value (φ - timesTest hp φ)) ⊆
      tsupport (value φ) \ {x | p =ᶠ[𝓝 x] 1} := by
  intro x hx
  have eq (z : L) : value (φ - timesTest hp φ) z = value φ z - p z * value φ z :=
    congrArg (value φ z - ·) (timesTest_value hp φ z)
  constructor
  · by_contra hn
    refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with y hy
    simp [eq,show value φ y = 0 from hy]
  · intro hn
    refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    filter_upwards [show p =ᶠ[𝓝 x] 1 from hn] with y hy
    simp [eq,show p y = 1 from hy]

theorem local_ext (h : ∀ a ∈ e.exp ⁻¹' Ω, ∃ U ∈ 𝓝 a,
    ∀ φ : Test e Ω, tsupport (value φ) ⊆ U → F φ = H φ) : F = H := by
  classical
  apply LinearMap.ext
  intro φ
  let K := tsupport (value φ)
  have ex (x : K) : ∃ (p : L → ℝ) (hp : ContDiff ℝ ∞ p), p =ᶠ[𝓝 x.val] 1 ∧
      ∀ ψ : Test e Ω, F (timesTest hp ψ) = H (timesTest hp ψ) := by
    obtain ⟨U,hu,eq⟩ := h x.val (value_support φ x.property)
    obtain ⟨p,hp,sub,one⟩ := cutoff hu
    exact ⟨p,hp,one,fun ψ => eq _ ((timesTest_support hp ψ).trans
      (inter_subset_left.trans sub))⟩
  choose p hp one eq using ex
  let U (x : K) := {y | p x =ᶠ[𝓝 y] 1}
  obtain ⟨s,hs⟩ := (value_compact φ).isCompact.elim_finite_subcover U
    (fun x => isOpen_setOfPred_eventually_nhds) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,one ⟨x,hx⟩⟩)
  suffices all : ∀ t : Finset K, ∀ ψ : Test e Ω,
      tsupport (value ψ) ⊆ ⋃ x ∈ t, U x → F ψ = H ψ from all s φ hs
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro ψ hψ
    have zero : ψ = 0 := by
      apply value_ext
      intro x
      exact image_eq_zero_of_notMem_tsupport (fun hx => by simpa using hψ hx)
    simp [zero]
  | @insert x t _ ih =>
    intro ψ hψ
    rw [Finset.set_biUnion_insert] at hψ
    have sub := cutoff_rem (hp x) ψ
    have rem := ih (ψ - timesTest (hp x) ψ)
      (fun z hz => (hψ (sub hz).1).resolve_left (sub hz).2)
    rwa [map_sub,map_sub,eq,sub_left_inj] at rem

end QINilpotent.PaperII.Weak
