module

public import QINilpotent.PaperI.FreePassing.Cases
public import QINilpotent.PaperI.FreeModel.Substitution

/-! Uniform tests on the free model in degrees three and four.
The third-degree test has no power hypothesis. The fourth uses the
earlier vanishing and the power estimate encoded by eligibility. -/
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

set_option maxHeartbeats 600000 in
theorem passing_third :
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
      ∀ q : Piece (third I) (fourth I) Z,
        ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/5 ∧ ∀ κ : ℝ, 0 < κ → κ ≤ ε/20 →
          Nonempty (GoodSets μ (Passing W.H a (ordinary F (X.project 0)) ρ J.subtype π
            (W.pairReading X hm) (W.third h3 (induced (tensor V q.p) E p)) κ ε)) := by
  let _ := ExpChart.lieRing Q.smooth
  let _ := ExpChart.lieAlgebra Q.smooth
  intro _ _ I V R₂ hn b E p J c W h3 hm ρ hρ into mark π pr q
  exact passing (Z₀ := Z) Q P X Y r hz h mom hc one reg s I V R₂ hn W h3 hm ρ hρ into mark π pr
    q.p (eligible_triple V q _) (.inl ⟨q,rfl⟩)

variable {Z₀ : Type*} [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀] [FiniteDimensional ℝ Z₀]

set_option maxHeartbeats 600000 in
theorem passing_fourth :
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
      ∀ q₀ : Piece (third I) (fourth I) Z₀, (induced (tensor V q₀.p) E p).T = 0 →
      ∀ q : Piece (fourth I) (fifth I) Z,
        Eligible V (b.DOver V P E) (fun l => errorSize V l a S θ) E q.p →
        ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/5 ∧ ∀ κ : ℝ, 0 < κ → κ ≤ ε/20 →
          Nonempty (GoodSets μ (Passing W.H a (ordinary F (X.project 0)) ρ J.subtype π
            (W.pairReading X hm) (W.third h3 (induced (tensor V q.p) E p)) κ ε)) := by
  let _ := ExpChart.lieRing Q.smooth
  let _ := ExpChart.lieAlgebra Q.smooth
  intro _ _ I V R₂ hn b E p J c W h3 hm ρ hρ into mark π pr q₀ van q el
  exact passing (Z₀ := Z₀) Q P X Y r hz h mom hc one reg s I V R₂ hn W h3 hm ρ hρ into mark π pr
    q.p el (.inr ⟨q₀,q,van,rfl⟩)

end QINilpotent.PaperI.Geometry.Free
