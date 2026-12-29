module

public import QINilpotent.PaperI.DetectMark.Factor

/-! A uniform family of passing tests forces any compatible cubic on the stable image to vanish. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric
open Cuts PaperII.Weak

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
variable [IsTopologicalGroup H] {m : ℕ} (D : CentralFiltration d m)
variable [IsProbabilityMeasure μ]
variable {F : Cocycle μ G d} (Q : Split D) (r : F.Acts S) {z : Values M (Hilbert μ)}
    (hz : PolyMoments μ (rep z)) (h : (r.change Q hz.all).Marked e S θ)
variable [IsTopologicalGroup G] [FiniteDimensional ℝ L] {c : ℕ} (C : CentralFiltration e c)
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    (mom : ∀ t, PolyMoments μ (rep (θ t)))
    (reg : UniformFirst e (ordinary F (Q.project 0)))
    {B : Set G} {R : Set H} (b₀ : IsCompact B) (b₁ : B ∈ 𝓝 (1 : G))
    (cpt : IsCompact R) (r₁ : R ∈ 𝓝 (1 : H)) {K : ℕ}
    (qi : ∀ ω, WordQI B R K (originalMap F ω))
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
attribute [local instance] gradedMetric graded_left
include h C mom reg b₀ b₁ cpt r₁ qi

set_option maxHeartbeats 1300000 in
theorem passing_zero :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (hn : Attains I θ),
      let b := h.firstMap D C I hn
      let E := stable (residual S θ V C b)
      let p := (Q.project 0).comp V.s
      let J := Image E p
      ∀ (τ : Triple J Z) (q : Z →ₗ[ℝ] M),
      (∀ x y z : J, q (τ.T x y z) = (graded Q).stratified.tensor.T x.val y.val z.val) →
      (∀ (P : Split C) (φ : L → M), F.Limit P Q φ →
        ∀ {n : ℕ} (W : Free.Model J n) (h3 : 3 ≤ n) (hm : m ≤ n)
          (ρ : W.G →* G), Continuous ρ → (∀ g, ρ g ∈ b.DOver V C E) →
          (∀ v, φ (P.pr 0 (e.exp.symm (ρ (W.H.horizontal.lift v)))) = (v.val : Q.Layer 0).val) →
        ∀ π : Q.Layer 0 →ₗ[ℝ] J, (∀ v : J, π v.val = v) →
          ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/5 ∧ ∀ κ : ℝ, 0 < κ → κ ≤ ε/20 →
            Nonempty (GoodSets μ (Passing W.H e (ordinary F (Q.project 0)) ρ J.subtype π
              (W.pairReading Q hm) (W.third h3 τ) κ ε))) →
      τ.T = 0 := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I V hn b E p J τ q factor build
  obtain ⟨P⟩ := split_exists C
  obtain ⟨Φ,lim,first⟩ := marked_limit D Q r hz h C P
  obtain ⟨π,hπ⟩ := J.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have pr (v : J) : π v.val = v := LinearMap.congr_fun hπ v
  obtain ⟨Y,hy⟩ := lift_marking b V E (Q.project 0) Q.ordinary.kill
  let n := max 4 (max c m)
  have h3 : 3 ≤ n := by unfold n; omega
  have hm : m ≤ n := by unfold n; omega
  have hc : c ≤ n := by unfold n; omega
  let W := Free.model J (show 0 < n by omega)
  let ρ := W.hom C hc Y
  have hρ : Continuous ρ := W.cont C hc Y
  have into (g) : ρ g ∈ b.DOver V C E := hom_over b V E C W hc Y (fun v => (hy v).1) g
  have mark (v : J) : Φ.map (P.pr 0 (e.exp.symm (ρ (W.H.horizontal.lift v)))) =
      (v.val : Q.Layer 0).val := by
    rw [first]
    unfold ρ
    rw [W.hom_lift,e.exp.symm_apply_apply]
    exact congrArg Subtype.val (hy v).2
  have tests := build P Φ.map lim W h3 hm ρ hρ into mark π pr
  by_contra nz
  obtain ⟨l,hl,ch⟩ := Free.some_chord Φ W h3 hm hρ mark reg b₀ b₁ cpt r₁ qi τ q factor tests nz
  obtain ⟨_,hB⟩ := h.cuts C
  refine hl (no_chords D Q r hz h C mom hB I V hn π pr l (fun v => ?_))
  refine ⟨Y v,(hy v).1.1,(hy v).2,?_⟩
  have w := ch v
  unfold ρ at w
  simp only [W.hom_lift,e.exp.symm_apply_apply] at w
  exact w

end QINilpotent.PaperI.Geometry
