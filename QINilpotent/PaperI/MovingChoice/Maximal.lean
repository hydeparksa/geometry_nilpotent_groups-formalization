module

public import QINilpotent.PaperI.MovingChoice.Limit

/-! Maximal representing laws. Order probabilities with the same first moments by their second moments. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull.Decomposition
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open TopologicalSpace Metric

variable {X ι : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (I : ι → C(X,ℝ))

def Centre (x : X) (σ : ProbabilityMeasure X) : Prop :=
  ∀ i, ∫ y, I i y ∂(σ : Measure X) = I i x

noncomputable def square (σ : ProbabilityMeasure X) (i : ι) :=
  ∫ y, (I i y)^2 ∂(σ : Measure X)

def MaximalVariance (σ : ProbabilityMeasure X) : Prop :=
  ∀ τ : ProbabilityMeasure X, (∀ i, ∫ y, I i y ∂(σ : Measure X) = ∫ y, I i y ∂(τ : Measure X)) →
    (∀ i, square I σ i ≤ square I τ i) → ∀ i, square I τ i ≤ square I σ i

omit [T2Space X] [SecondCountableTopology X] in
theorem centre_closed (x : X) : IsClosed {σ | Centre I x σ} := by
  rw [show {σ | Centre I x σ} =
      ⋂ i, {σ : ProbabilityMeasure X | (∫ y, I i y ∂(σ : Measure X)) = I i x} by
    ext; simp [Centre]]
  exact isClosed_iInter fun i =>
    isClosed_eq (ProbabilityMeasure.continuous_integral_of_compactSpace _) continuous_const

omit [T2Space X] [SecondCountableTopology X] in
theorem square_cont (i : ι) : Continuous (fun σ => square I σ i) := by
  unfold square
  exact ProbabilityMeasure.continuous_integral_of_compactSpace
    (⟨fun y => (I i y)^2,(I i).continuous.pow 2⟩ : C(X,ℝ))

theorem maximal_variance (x : X) :
    ∃ σ, Centre I x σ ∧ MaximalVariance I σ := by
  let A := {σ | Centre I x σ}
  have : CompactSpace A := isCompact_iff_compactSpace.mp (centre_closed I x).isCompact
  have : Nonempty A := ⟨⟨⟨Measure.dirac x,inferInstance⟩,fun i =>
    integral_dirac _ _⟩⟩
  let R (σ τ : A) := ∀ i, square I σ.val i ≤ square I τ.val i
  have trans : ∀ {σ τ ρ}, R σ τ → R τ ρ → R σ ρ := fun a b i => le_trans (a i) (b i)
  have bounds : ∀ c : Set A, IsChain R c → c.Nonempty → ∃ z, ∀ u ∈ c, R u z := by
    intro c hc ne
    have := ne.to_subtype
    let D (z : c) := {u | R z.val u}
    have hd (z : c) : IsClosed (D z) := by
      rw [show D z = ⋂ i, {u : A | square I z.val.val i ≤ square I u.val i} by
        ext u; simp [D,R]]
      exact isClosed_iInter fun i =>
        isClosed_le continuous_const ((square_cont I i).comp continuous_subtypeVal)
    have hdir : Directed (· ⊇ ·) D := by
      intro i j
      by_cases eq : i.val = j.val
      · exact ⟨i,Subset.rfl,by rw [Subtype.ext eq]⟩
      rcases hc i.property j.property eq with h|h
      · exact ⟨j,fun _ => trans h,Subset.rfl⟩
      · exact ⟨i,Subset.rfl,fun _ => trans h⟩
    obtain ⟨u,hu⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      D hdir (fun i => ⟨i.val,fun _ => le_rfl⟩) (fun i => (hd i).isCompact) hd
    exact ⟨u,fun z hz => mem_iInter.mp hu ⟨z,hz⟩⟩
  obtain ⟨σ,hσ⟩ := exists_maximal_of_nonempty_chains_bounded bounds trans
  exact ⟨σ.val,σ.property,fun τ ht =>
    hσ ⟨τ,fun i => (ht i).symm.trans (σ.property i)⟩⟩

end QINilpotent.PaperI.Hull.Decomposition
