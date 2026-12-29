module

public import QINilpotent.PaperI.ExteriorMove.Prefix

/-! A map out of the free pair into a larger list. Equality on a basis
checks the physical homomorphism as well as the weighted dilations. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open Cuts Mark Scaling Areas Transfer
variable {G L H W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [Group H] [MetricSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : ExpChart G L} {d : ExpChart H W} {σ : DyadicLaw H}
    {π : H →* G} {X Y : L} {P Q : W} {a b : ℝ}
open Geometry
variable [FiniteDimensional ℝ W] [FiniteDimensional ℝ L]
    {c m k : ℕ} (C : CentralFiltration e c) (D₀ : CentralFiltration d m)
    {α : Type*} [Fintype α] (W₀ : Free.Model (α → ℝ) k) (v : Basis α ℝ (α → ℝ))
    (lc : c ≤ k) (lm : m ≤ k) (U : α → W) (V : α → L) (w : α → ℝ)
    (hπ : Continuous π) (match' : ∀ j, Corresponds d σ π e (U j) (V j) (w j))

include match'

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem intertwines (n : ℕ) (g : W₀.G) :
    W₀.hom D₀ lm (v.constr ℝ U) ((weighted W₀.substitution v w).act n g) =
      σ.act n (W₀.hom D₀ lm (v.constr ℝ U) g) := by
  change ((W₀.hom D₀ lm _).comp (W₀.substitution.act (diagonal v w n))) g =
    ((σ.act n).comp (W₀.hom D₀ lm _)) g
  rw [W₀.hom_substitution,W₀.hom_comp D₀ lm _ D₀ lm _ (σ.cont _)]
  apply congrArg (fun B => W₀.hom D₀ lm B g)
  apply v.ext
  intro j
  rw [LinearMap.comp_apply,LinearMap.comp_apply,diagonal_val,map_smul,v.constr_basis,
    ContinuousLinearMap.coe_coe,zpow_natCast]
  exact ((match' j).eig n).symm

include hπ in
theorem physical_map :
    π.comp (W₀.hom D₀ lm (v.constr ℝ U)) = W₀.hom C lc (v.constr ℝ V) := by
  rw [W₀.hom_comp _ _ _ C lc _ hπ]
  apply congrArg (W₀.hom C lc)
  apply v.ext
  intro j
  rw [LinearMap.comp_apply,v.constr_basis,v.constr_basis]
  exact (match' j).log hπ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {i : E →ₗ[ℝ] W} {δ : Dilations H} (T : Stratified d δ i m)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace H] [BorelSpace H] {ν : Measure H} [IsHaarMeasure ν]
    [ν.IsMulRightInvariant] [MeasurableSpace W₀.G] [BorelSpace W₀.G]
    {η : Measure W₀.G} [IsHaarMeasure η] [η.IsMulRightInvariant]
    {S : Action G (Hilbert μ)} {f : G → Hilbert μ} (hf : Continuous f)
    (add : Scaling.Additive S f)

include add in
theorem link :
    let τ := weighted W₀.substitution v w
    let r := W₀.hom C lc (v.constr ℝ V)
    Link W₀.H T (W₀.cont T.central lm (v.constr ℝ U)) η ν σ (Transfer.pull S π)
      (atHeight 1 (sampled W₀.e η τ (f ∘ r) (hf.comp (W₀.cont _ _ _))))
      (atHeight 1 (sampled d ν σ (f ∘ π) (hf.comp hπ))) := by
  intro τ r x
  let p := W₀.hom T.central lm (v.constr ℝ U)
  have he := physical_map C T.central W₀ v lc lm U V w hπ match'
  have H' (n : ℕ) (g : H) (z : W₀.G) :
      sample σ (f ∘ π) n (g * p z) = sample σ (f ∘ π) n g +
        (Transfer.pull S π).T (σ.act n g) (sample τ (f ∘ r) n z) := by
    have hg : π (σ.act n (p z)) = r (τ.act n z) := by
      rw [← intertwines T.central W₀ v lm U V w match']
      exact DFunLike.congr_fun he _
    simp only [sample,Function.comp_apply,map_mul,hg]
    exact add _ _
  exact (Aligned.first (η := η) (ν := ν) (stratifiedLaw W₀.H) (W₀.cont _ _ _)
    (stratifiedLaw T) (sample_cont σ (hf.comp hπ)) (sample_cont τ (hf.comp (W₀.cont _ _ _)))
    H' x).smul (fun n => ((2^n:ℝ)^(1:ℝ))⁻¹)

end Exterior

end QINilpotent.PaperI
