module

public import QINilpotent.PaperI.ConeIdentification.Output

/-! Paper I §7, le:liftcone. The two Lipschitz bounds are uniform over all families and their ordinary limits. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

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

include hc mark

theorem le_liftcone {B : Set G} {R : Set H} (b : IsCompact B) (b₁ : B ∈ 𝓝 (1 : G))
    (r : IsCompact R) (r₁ : R ∈ 𝓝 (1 : H)) (K : ℕ) :
    ∃ C J : ℝ≥0, ∀ {l : Filter I} [l.NeBot] {t : I → ℝ} {g : I → G → H}
      {u : I → X → U} {f : X → U} {A : ℝ≥0},
      Tendsto t l (𝓝[>] 0) →
      (∀ j, WordQI B R K (g j)) →
      (∀ᶠ j in l, LipschitzWith A (u j)) →
      (∀ x, Tendsto (fun j => readout Q δ ρ (t j) (g j) x - (u j x).val) l (𝓝 0)) →
      E.Tests l u → (∀ x, Tendsto (fun j => u j x) l (𝓝 (f x))) →
      ∃ V : (X ⧸ E.relations) ≃ (X ⧸ E.relations), V 1 = 1 ∧
        LipschitzWith C V ∧ LipschitzWith J V.symm ∧
        ∀ x, E.stratified.horizontal.p (V (E.project x)) = f x := by
  obtain ⟨A₀,J₀,cone⟩ := word_limit (I := I) P Q b b₁ r r₁ K
  obtain ⟨A₁,J₁,restrict⟩ := Φ.restrict_bound U A₀ J₀
  obtain ⟨C,J,lift⟩ := E.word_limit (I := I) A₁ J₁
  refine ⟨C,J,?_⟩
  intro l _ t g u f A ht hg hu drop tests lim
  let L := Ultrafilter.of l
  have le : (L : Filter I) ≤ l := Ultrafilter.of_le _
  obtain ⟨W,hW⟩ := cone L t (ht.mono_left le) g hg
  have eq := identify Φ E (ht.mono_left le) hc mark hW
    (fun x => (drop x).mono_left le) (fun x => (lim x).mono_left le)
  have inside (x : (graded Q).stratified.horizontal.H U) :
      (graded Q).stratified.horizontal.p (Φ.restrictMap U (points P Q W) x) ∈ U := by
    obtain ⟨y,rfl⟩ := graded_onto ((graded Q).stratified.leaf U) E.graded Function.surjective_id x
    rw [eq]
    exact (f y).property
  obtain ⟨φ,hφ,one,hl,hi⟩ := restrict _ hW.one hW.bilip.1 hW.bilip.2 inside
  refine lift hu lim tests hl hi one (fun x => ?_)
  rw [Stratified.leaf_projection]
  apply Subtype.ext
  change (graded Q).stratified.horizontal.p (φ (E.π x)).val = _
  rw [hφ,eq]

end QINilpotent.PaperI.Geometry
