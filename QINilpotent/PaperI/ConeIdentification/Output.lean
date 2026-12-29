module

public import QINilpotent.PaperI.ConeIdentification.Source

/-! The first test identifies the entire first projection of the ordinary limit. -/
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
    {I : Type*} {l : Filter I} {t : I → ℝ} (ht : Tendsto t l (𝓝[>] 0))
    {ρ : X →* G} (hc : Continuous ρ)
    (mark : ∀ v, Φ.map (P.pr 0 (e.exp.symm (ρ (S.horizontal.lift v)))) = (v.val : Q.Layer 0).val)
variable {A J : ℝ≥0} {g : I → G → H} {B : L ≃ M}
    (h : Cone P Q l t g A J B)

noncomputable def readout (Q : Split D) (δ : Dilations X) (ρ : X →* G)
    (r : ℝ) (g : G → H) (x : X) : Q.Layer 0 :=
  r • Q.project 0 (d.exp.symm (g (ρ (δ.δ r⁻¹ x))))

include ht hc mark h
omit [IsIsometricSMul X X] in
theorem output_limit (x : X) :
    Tendsto (fun j => readout Q δ ρ (t j) (g j) x) l
      (𝓝 ((graded Q).stratified.horizontal.p (Φ.restrictMap U (points P Q B) (E.π x)))) := by
  change Tendsto _ _ (𝓝 ((graded Q).stratified.horizontal.p
    (Q.coord (B (Φ.map.symm (E.π x).val.log)))))
  rw [graded_first]
  exact (h.map (aligned Φ E ht hc mark x)).first

variable [l.NeBot] {f : X → U} {u : I → X → U}
    (drop : ∀ x, Tendsto (fun j => readout Q δ ρ (t j) (g j) x - (u j x).val) l (𝓝 0))
    (lim : ∀ x, Tendsto (fun j => u j x) l (𝓝 (f x)))

include drop lim in
omit [IsIsometricSMul X X] in
theorem identify (x : X) :
    (graded Q).stratified.horizontal.p (Φ.restrictMap U (points P Q B) (E.π x)) = (f x).val := by
  have hh := tendsto_nhds_unique
    ((output_limit Φ E ht hc mark h x).sub (continuous_subtypeVal.continuousAt.tendsto.comp
      (lim x))) (drop x)
  exact sub_eq_zero.mp hh

end QINilpotent.PaperI.Geometry
