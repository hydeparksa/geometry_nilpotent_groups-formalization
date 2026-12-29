module

public import QINilpotent.PaperI.FreePassing.Trials

/-! The two intrinsic degrees share the same passage from cubic rays
to uniform tests. In degree four, apply the degree-three comparison
first to put every cubic word in the next term of the central series. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Free
open Module Set
open Cuts PaperII Detection Mark Scaling Filter Topology MeasureTheory PaperII.Weak
open scoped NNReal ENNReal Pointwise

universe u
variable {Ω T : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A R M : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    {d : ExpChart R M} {m : ℕ} (Q : CentralFiltration d m)
    {a : ExpChart A T} {n : ℕ} (P : CentralFiltration a n)
    {F : Cocycle μ A d} {S : Action A (Hilbert μ)}
    {θ : T →ₗ[ℝ] Values M (Hilbert μ)}
variable {U B Z : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [AddCommGroup B] [Module ℝ B] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] (X : Split Q) (Y : Split P)
    (r : F.Acts S) {z : Values M (Hilbert μ)} (hz : PolyMoments μ (rep z))
    (h : (r.change X hz.all).Marked a S θ)
    (mom : ∀ t, PolyMoments μ (rep (θ t)))
    (hc : OnCompacts μ F.b) (one : ∀ ω, F.b 1 ω = 0)
    (reg : UniformFirst a (ordinary F (X.project 0))) {Φ : T → M} (s : F.Limit Y X Φ)

include h mom hc one reg s
variable {Z₀ : Type*} [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀] [FiniteDimensional ℝ Z₀]

set_option maxHeartbeats 1600000 in
theorem passing :
    let _ := ExpChart.lieRing Q.smooth
    let _ := ExpChart.lieAlgebra Q.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (_R₂ : Piece (second I) (third I) B)
      (hn : Attains I θ),
      let b := h.firstMap Q P I hn
      let E := stable (residual S θ V P b)
      let p := (X.project 0).comp V.s
      let J := Image E p
      ∀ {c : ℕ} (W : Model J c) (h3 : 3 ≤ c) (hm : m ≤ c)
        (ρ : W.G →* A), Continuous ρ → (∀ g, ρ g ∈ b.DOver V P E) →
        (∀ v, Φ (Y.pr 0 (a.exp.symm (ρ (W.H.horizontal.lift v)))) = (v.val : X.Layer 0).val) →
      ∀ π : X.Layer 0 →ₗ[ℝ] J, (∀ v : J, π v.val = v) →
      ∀ q : M →ₗ[ℝ] Z, Eligible V (b.DOver V P E) (fun l => errorSize V l a S θ) E q →
        ((∃ q₃ : Piece (third I) (fourth I) Z, q = q₃.p) ∨
          ∃ (q₀ : Piece (third I) (fourth I) Z₀) (q₄ : Piece (fourth I) (fifth I) Z),
            (induced (tensor V q₀.p) E p).T = 0 ∧ q = q₄.p) →
        ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/5 ∧ ∀ κ : ℝ, 0 < κ → κ ≤ ε/20 →
          Nonempty (GoodSets μ (Passing W.H a (ordinary F (X.project 0)) ρ J.subtype π
            (W.pairReading X hm) (W.third h3 (induced (tensor V q) E p)) κ ε)) := by
  let _ := ExpChart.lieRing Q.smooth
  let _ := ExpChart.lieAlgebra Q.smooth
  intro _ _ I V R₂ hn b E p J c W h3 hm ρ hρ into mark π pr q el cases
  obtain ⟨ε,path,read⟩ := trials Q P X Y r hz h mom hc one reg s I V R₂ hn W h3 hm ρ hρ into mark π pr q el
  have hi : d.ideal I.toSubmodule := fun _ _ hy => I.lie_mem hy
  have mK : d.matches (Q.subgroup hi.closedUnder) I.toSubmodule := Q.exp_mem hi.closedUnder
  have mJ : a.matches (b.D P) (FirstMap.inner (avg θ) I) := b.exp_mem P
  obtain ⟨A₁⟩ := split_exists (restrict P mJ)
  obtain ⟨A₂⟩ := split_exists (restrict Q mK)
  obtain ⟨_,hB⟩ := h.cuts P
  have cmp := h.velocity.grinner P Q h.acts h.strong h.bounded h.stationary hB
    h.dims I (h.mc Q P) hn b mK A₁ A₂
  have inside (g : W.G) : ρ g ∈ b.D P := (into g).1
  have compact : OnCompacts μ (r.change X hz.all).b := hc.adjust X hz
  let p₂ := projectPair E p (pairing V R₂ q) ((X.project 1).comp R₂.s)
  let q₃ := W.third h3 (induced (tensor V q) E p)
  refine ⟨ε,path.pos,path.small,fun κ hp hk => ?_⟩
  rcases cases with ⟨q',rfl⟩ | ⟨q₀,q',van,rfl⟩
  · have raw := le_cubicrel_third Q P mJ A₁ W.H hρ inside compact q₃ (π.comp p) p₂
      I mK A₂ cmp V R₂ q' read
    exact le_nets P hρ π W.H Q X.ordinary.kill reg path raw.2 (.inl rfl) hk hp
  · obtain ⟨_,_,read₀⟩ := trials Q P X Y r hz h mom hc one reg s I V R₂ hn W h3 hm ρ hρ into mark π pr
      q₀.p (eligible_triple V q₀ _)
    have old (y : W.L) (hy : y ∈ stratum W.e W.i 2) :
        innerMap (e := W.e) P mJ hρ inside y ∈ series (restrict P mJ) 3 := by
      apply cubic_third Q P mJ A₁ W.H hρ inside hy I mK A₂ cmp q₀
      have r₀ := read₀ y hy
      rwa [W.third_zero h3 van hy] at r₀
    have raw := le_cubicrel_fourth Q P mJ A₁ hρ inside compact q₃ (π.comp p) p₂ old
      I mK A₂ cmp V R₂ q' read
    exact le_nets P hρ π W.H Q X.ordinary.kill reg path raw.2 (.inr rfl) hk hp

end QINilpotent.PaperI.Geometry.Free
