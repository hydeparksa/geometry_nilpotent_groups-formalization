module

public import QINilpotent.PaperI.NetLimits.Output

/-! Paper I §7. Every ordinary subsequential limit on the good sets lifts with uniform bounds, even at moving bases. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

open Scaling
variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c}
    (P : Split C)
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m}
    (Q : Split D)

attribute [local instance] gradedMetric graded_left
variable {P Q} (Φ : Identification P Q)
    {U : Submodule ℝ (Q.Layer 0)}
    {X W Z : Type*} [Group X] [MetricSpace X] [IsTopologicalGroup X] [IsIsometricSMul X X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {a : ExpChart X W} {i : U →ₗ[ℝ] W} {δ : Dilations X} {n : ℕ}
    {S : Stratified a δ i n} (E : Extension S ((graded Q).stratified.leaf U) Z)
    {ρ : X →* G} (hc : Continuous ρ)
    (mark : ∀ v, Φ.map (P.pr 0 (e.exp.symm (ρ (S.horizontal.lift v)))) = (v.val : Q.Layer 0).val)
    {I : Type*}

attribute [local instance] Submodule.isClosed_of_finiteDimensional homogeneousQuotient isometric_quotient
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Cocycle μ G d} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {q₂ : W →ₗ[ℝ] Y} {π : Q.Layer 0 →ₗ[ℝ] U} {κ ε : ℝ}
variable (A : GoodSets μ (Passing S e (ordinary F (Q.project 0)) ρ U.subtype π q₂ E.third κ ε))
    (reg : UniformFirst e (ordinary F (Q.project 0)))
    {B : Set G} {R : Set H} (b : IsCompact B) (b₁ : B ∈ 𝓝 (1 : G))
    (cpt : IsCompact R) (r₁ : R ∈ 𝓝 (1 : H)) {K : ℕ}
    (qi : ∀ ω, WordQI B R K (originalMap F ω)) (hp : 0 < κ) (he : 0 < ε)

include hc mark reg b b₁ cpt r₁ qi hp he in
theorem GoodSets.liftcone :
    ∃ C J : ℝ≥0, ∀ {l : Filter I} [l.NeBot] {H₀ r : I → ℝ} {ω : I → Ω}
      {y : I → G} {f : X → U}, Tendsto H₀ l atTop →
      (∀ᶠ s in l, H₀ s ≤ r s ∧ r s ≤ (H₀ s)^2 ∧ ω s ∈ A.good (H₀ s) ∧
        ‖e.exp.symm (y s)‖ ≤ H₀ s^(A.n (H₀ s)+4)) →
      (∀ x, Tendsto (fun s => normalFirst δ (r s)⁻¹
        (movedFirst (ordinary F (Q.project 0)) ρ π (ω s) (y s)) x) l (𝓝 (f x))) →
      ∃ V : (X ⧸ E.relations) ≃ (X ⧸ E.relations), V 1 = 1 ∧
        LipschitzWith C V ∧ LipschitzWith J V.symm ∧
        ∀ x, E.stratified.horizontal.p (V (E.project x)) = f x := by
  obtain ⟨C,J,lift⟩ := le_liftcone (I := I) Φ E hc mark b b₁ cpt r₁ K
  obtain ⟨L,lip⟩ := reg.first_lip hc π S
  refine ⟨C,J,?_⟩
  intro l _ H₀ r ω y f large h lim
  have t := A.atScales hp he large h
  have hl : ∀ᶠ s in l, LipschitzWith L
      (π ∘ moved (ordinary F (Q.project 0)) ρ (ω s) (y s)) :=
    Eventually.of_forall fun s => lip _ _
  refine lift (A := L) (tendsto_inv_atTop_nhdsGT_zero.comp t.large)
    (fun s => rebased_qi (qi (ω s)) (y s)) ?_ ?_ (t.limits E hl) lim
  · filter_upwards [hl,t.large.eventually (eventually_gt_atTop (0:ℝ))] with s hL hr
    exact normal_lip hL (inv_pos.mpr hr) δ
  · intro x
    simpa only [Function.comp_apply,rebased_output,inv_inv,Submodule.subtype_apply] using t.off x

end QINilpotent.PaperI.Geometry
