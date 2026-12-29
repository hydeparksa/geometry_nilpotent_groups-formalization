module

public import QINilpotent.PaperI.ThresholdMarking.Basis
public import QINilpotent.PaperI.ThresholdPair.Theorem
public import QINilpotent.PaperI.ThresholdEnvelope.Theorem

/-! Applying the scalar pairing lemma to each pair of rows produces a single operator norm limit for all common cuts. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


namespace Threshold
open Cuts Mark
open scoped RealInnerProductSpace
universe u

variable {G : Type*} [Group G] [TopologicalSpace G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} [CompleteSpace E] {Y : L} {v u : E} (hS : S.Strong)
variable {V Z : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {α : L →ₗ[ℝ] Values V E} (B : L →ₗ[ℝ] Z) (γ : V →ₗ[ℝ] V →ₗ[ℝ] Z)
    {w : ℝ → ℝ} (hw : Envelope w) {z : ℕ → Values V E}

def Rows (e : ExpChart G L) (S : Action G E) (α : L →ₗ[ℝ] Values V E) (w : ℝ → ℝ) :=
  ∀ Y f, ∃ a : ℝ, Growth e S Y (α Y f) w a

noncomputable def target (e : ExpChart G L) (S : Action G E) (α : L →ₗ[ℝ] Values V E)
    (Y : L) : Z :=
  let b := finBasis ℝ V
  B Y + (1/2 : ℝ) • ∑ i, ∑ k,
    limit e S Y (α Y (b.coord i)) (α Y (b.coord k)) • γ (b i) (b k)

variable [IsTopologicalGroup G] (growth : Rows e S α w)
    (centred : ∀ Y, Centred S (α Y)) (integral : IntegrableGrowth w)
    {P : ℕ → Space S} (common : Common e P) (h : ∀ j, Plain e (P j) α (z j))

include hS hw growth centred integral common h

theorem pointwise (Y : L) :
    Tendsto (fun j => marking B γ (z j) α Y) atTop (𝓝 (target B γ e S α Y)) := by
  let b := finBasis ℝ V
  have hh (i k) : Tendsto (fun j => ⟪z j (b.coord i), α Y (b.coord k)⟫)
      atTop (𝓝 (limit e S Y (α Y (b.coord i)) (α Y (b.coord k)))) := by
    obtain ⟨_,u⟩ := growth Y (b.coord i)
    obtain ⟨_,v⟩ := growth Y (b.coord k)
    exact le_pairing hS hw hw u v ((dyadic_criterion hw).mp integral)
      common (centred Y _) (fun j => (h j _).2 Y)
  simp_rw [marking_apply,pair_formula]
  exact tendsto_const_nhds.add ((tendsto_finsetSum _ (fun i _ =>
    tendsto_finsetSum _ (fun k _ => (hh i k).smul_const (γ (b i) (b k))))).const_smul _)

theorem common_limit [FiniteDimensional ℝ L] :
    Tendsto (fun j => (marking B γ (z j) α).toContinuousLinearMap) atTop
      (𝓝 (assemble (target B γ e S α))) :=
  convergence (pointwise hS B γ hw growth centred integral common h)

end Threshold

end QINilpotent.PaperI
