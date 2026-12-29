module

public import QINilpotent.PaperI.MovingCone.Smoothed
public import QINilpotent.PaperI.MovingSlope.Theorem

/-! The exceptional origins belong to the same compact family, so no support restriction occurs in the flag bound. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

open Hull
universe u
variable {G : Type*} {L : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c} (P : Split C)
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)

attribute [local instance] gradedMetric graded_left
  Submodule.isClosed_of_finiteDimensional homogeneousQuotient isometric_quotient

variable {P Q} (Φ : Identification P Q)
    {B : Set G} {R : Set H} (b : IsCompact B) (b₁ : B ∈ 𝓝 (1 : G))
    (cpt : IsCompact R) (r₁ : R ∈ 𝓝 (1 : H))

variable {n : ℕ} (W : Free.Model (letters Q) n) (hc : c ≤ n) (le : m ≤ n)
    {ι : Type*} [Fintype ι] (f : Flag.Frame (extension Q W le).stratified.tensor ι)

variable {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {U : ℕ → G → H}
    (T : Family e d B R) (hu : ∀ k, U k ∈ T.carrier) (lim : ConeLimit Φ r U)

include b b₁ cpt r₁ hc hr hu lim

theorem fixedflag_hull :
    ∃ ν : ℝ, 0 < ν ∧ ν < 1 ∧ ∀ j k, f.w j ≤ f.w k →
      Fixed Φ U (row f j) (f.e k) ν := by
  obtain ⟨Ω,tΩ,co,sep,cnt,⟨π⟩⟩ := Family.model.{u,_,_,_,_} T
  let _ := borel Ω
  have : BorelSpace Ω := ⟨rfl⟩
  have : Nonempty Ω := ⟨π.symm ⟨U 0,hu 0⟩⟩
  have : Group.IsNilpotent G := Cuts.nilpotent C
  obtain ⟨μ,hμ,inv,_⟩ := (T.motion π).ergodic_probability
  have cov (k : ℕ) (g : G) : ∃ ω, originalMap (T.data π inv) ω = rebased (U k) g := by
    let V : T.carrier := ⟨_,T.shift _ (hu k) g⟩
    refine ⟨π.symm V,?_⟩
    change (T.data π inv).map _ = _
    rw [T.data_map π inv,π.apply_symm_apply]
  obtain ⟨ν,hν,hn,est⟩ := fixedflag Φ (T.regular π inv D _ Q.ordinary.kill)
    b b₁ cpt r₁ (T.word π inv) W hc le f hr cov (fun k => (T.qi _ (hu k)).based) lim
  exact ⟨ν,hν,hn,fun j k => est _ _ _ (f.in_layer (i := k) rfl)⟩

end QINilpotent.PaperI.Moving
