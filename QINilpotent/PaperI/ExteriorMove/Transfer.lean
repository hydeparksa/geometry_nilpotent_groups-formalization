module

public import QINilpotent.PaperI.ExteriorMove.Map

/-! Transfer from a two-letter list into any stratified list containing
the specified homogeneous directions. The target need not be free. -/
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
    {c m s : ℕ} {C : CentralFiltration e c}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {i : E →ₗ[ℝ] W} {δ : Dilations H} (T : Stratified d δ i m)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace H] [BorelSpace H] {ν : Measure H} [IsHaarMeasure ν]
    [ν.IsMulRightInvariant] [ν.IsInvInvariant] [MeasurableSpace W] [BorelSpace W]
    [IsProbabilityMeasure μ] {S : Action G (Hilbert μ)} {f : G → Hilbert μ} {hf : Continuous f}
    (add : Scaling.Additive S f) (strong : S.Strong) (J : Spatial S)
    (hπ : Continuous π) {D₀ ρ : ℝ} (hσ : Shrinks σ d D₀ ρ)
    (hν : IsAddHaarMeasure (ν.map d.exp.symm))
    (x : Corresponds d σ π e P X b) (y : Corresponds d σ π e Q Y a)

include add strong J hσ hν x y

theorem PairPower.move (h : PairPower C s X Y b a f hf) :
    ∃ B : ℕ, High (Square μ) (ν.map d.exp.symm) ((D (stratifiedLaw T) P ^ (B+1))
      (atHeight 1 (sampled d ν σ (f ∘ π) (hf.comp hπ)))) := by
  let k := c + m + s + 1
  let W₀ := Free.model (Bool → ℝ) (show 0 < k by unfold k; omega)
  let v := Ordered.Data.basis Bool
  have lc : c ≤ k := by unfold k; omega
  have lm : m ≤ k := by unfold k; omega
  have ls : s ≤ k := by unfold k; omega
  let U := fun j : Bool => cond j Q P
  let V := fun j : Bool => cond j Y X
  let w := fun j : Bool => cond j a b
  have eq (j : Bool) : Corresponds d σ π e (U j) (V j) (w j) := by
    cases j; exact x; exact y
  let A := v.constr ℝ U
  have lift (j : Bool) :
      W₀.e.logHom d (W₀.hom T.central lm A) (W₀.cont _ _ _) (W₀.i (v j)) = U j :=
    (W₀.linear_lift _ _ _ (v j)).trans (v.constr_basis ℝ _ _)
  apply Transport.with_haar W₀.H
  intro _ _ η _ _ _ _ _ _ hη
  have L := link (η := η) (ν := ν) C W₀ v lc lm U V w hπ eq T hf add
  obtain ⟨_,hi⟩ := h W₀ v lc ls η hη
  exact L.power (pullStrong strong hπ) (pullSpatial J π) hσ hν hη (lift false) hi

theorem PairRelation.move {j : ℕ} {t : ℝ} (h : PairRelation C s X Y b a f hf j t) :
    ∃ g : ℕ → ℝ, (t = 0 → g = 0) ∧ ∃ B : ℕ,
      Relation T (ν.map d.exp.symm) P (fun l => (d.ad P ^ l) Q) b j (c+1) B g
        (atHeight 1 (sampled d ν σ (f ∘ π) (hf.comp hπ))) := by
  let k := c + m + s + 1
  let W₀ := Free.model (Bool → ℝ) (show 0 < k by unfold k; omega)
  let v := Ordered.Data.basis Bool
  have lc : c ≤ k := by unfold k; omega
  have lm : m ≤ k := by unfold k; omega
  have ls : s ≤ k := by unfold k; omega
  let U := fun j : Bool => cond j Q P
  let V := fun j : Bool => cond j Y X
  let w := fun j : Bool => cond j a b
  have eq (j : Bool) : Corresponds d σ π e (U j) (V j) (w j) := by
    cases j; exact x; exact y
  let A := v.constr ℝ U
  have lift (j : Bool) :
      W₀.e.logHom d (W₀.hom T.central lm A) (W₀.cont _ _ _) (W₀.i (v j)) = U j :=
    (W₀.linear_lift _ _ _ (v j)).trans (v.constr_basis ℝ _ _)
  apply Transport.with_haar W₀.H
  intro _ _ η _ _ _ _ _ _ hη
  have L := link (η := η) (ν := ν) C W₀ v lc lm U V w hπ eq T hf add
  obtain ⟨g,hg,hi⟩ := h W₀ v lc ls η hη
  exact ⟨g,hg,L.relation (pullStrong strong hπ) (pullSpatial J π) hσ hν hη
    (lift false) (lift true) hi⟩

end Exterior

end QINilpotent.PaperI
