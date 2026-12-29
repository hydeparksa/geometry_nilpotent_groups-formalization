module

public import QINilpotent.PaperI.FreePassing.Theorem
public import QINilpotent.PaperI.DetectScales.LeastChord

/-! From a nonzero tensor on the stable image and the passing tests
to one slow chord. Only the values of the ordinary factor on triples
need to lie in the leaf. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Free
open Module Set
open Cuts PaperII Detection Mark Scaling Filter Topology MeasureTheory PaperII.Weak
open scoped NNReal ENNReal Pointwise

attribute [local instance] gradedMetric graded_left Submodule.isClosed_of_finiteDimensional
  homogeneousQuotient isometric_quotient

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {n : ℕ} {C : CentralFiltration e n} {P : Split C}
    {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} {Q : Split D}
    (Φ : Identification P Q) {U : Submodule ℝ (Q.Layer 0)}
    {c : ℕ} (W : Model U c) (h3 : 3 ≤ c) (hm : m ≤ c)
    {ρ : W.G →* G} (hc : Continuous ρ)
    (mark : ∀ v, Φ.map (P.pr 0 (e.exp.symm (ρ (W.H.horizontal.lift v)))) = (v.val : Q.Layer 0).val)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Cocycle μ G d} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {π : Q.Layer 0 →ₗ[ℝ] U} (reg : UniformFirst e (ordinary F (Q.project 0)))
    {B : Set G} {R : Set H} (b : IsCompact B) (b₁ : B ∈ 𝓝 (1 : G))
    (cpt : IsCompact R) (r₁ : R ∈ 𝓝 (1 : H)) {K : ℕ}
    (qi : ∀ ω, WordQI B R K (originalMap F ω))

include hc mark reg b b₁ cpt r₁ qi

set_option maxHeartbeats 800000 in
theorem some_chord (τ : Triple U Z) (p : Z →ₗ[ℝ] M)
    (factor : ∀ x y z : U, p (τ.T x y z) =
      (graded Q).stratified.tensor.T x.val y.val z.val)
    (tests : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/5 ∧ ∀ κ : ℝ, 0 < κ → κ ≤ ε/20 →
      Nonempty (GoodSets μ (Passing W.H e (ordinary F (Q.project 0)) ρ U.subtype π
        (W.pairReading Q hm) (W.third h3 τ) κ ε)))
    (nz : τ.T ≠ 0) :
    ∃ l : Dual ℝ U, l ≠ 0 ∧ ∀ v : U, ChordSmall μ (fun r ω =>
      l (π (ordinary F (Q.project 0) ω
        (e.exp (r • e.exp.symm (ρ (W.H.horizontal.lift v))))))) := by
  let T := (graded Q).stratified.leaf U
  let N := Stratified.leafSpace Q.chart (Q.Layer 0).subtype U
  obtain ⟨r,hr⟩ := N.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have leaf (x y z : U) : (r.comp p) (τ.T x y z) = T.tensor.T x y z := by
    rw [LinearMap.comp_apply,factor,← (graded Q).stratified.leaf_tensor U]
    exact LinearMap.congr_fun hr (T.tensor.T x y z)
  let E := W.extension h3 T hm τ (r.comp p) leaf
  obtain ⟨ε,he,hs,pass⟩ := tests
  have hp : 0 < ε/20 := by positivity
  obtain ⟨A⟩ := pass _ hp le_rfl
  exact GoodSets.some_chord Φ E hc mark A reg b b₁ cpt r₁ qi hp he W.substitution (by linarith)
    (W.extension_nonzero h3 T hm τ (r.comp p) leaf nz)

end QINilpotent.PaperI.Geometry.Free
