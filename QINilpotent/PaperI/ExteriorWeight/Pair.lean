module

public import QINilpotent.PaperI.ExteriorLong.Interface
public import QINilpotent.PaperI.ExteriorCost.Relation
public import QINilpotent.PaperI.TransportEqual.Free

/-! Two kinds of estimates on a free pair. In both of them the first
letter is the one whose derivatives will be transferred. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open Cuts Mark Detection Scaling Areas Transfer Traces Transport Geometry Ordered Loops
variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {c : ℕ} (C : CentralFiltration e c)
    {m : ℕ} {X Y : L} {b a : ℝ} {f : G → Hilbert μ} {hf : Continuous f}

def PairPower (m : ℕ) (X Y : L) (b a : ℝ) (f : G → Hilbert μ) (hf : Continuous f) : Prop :=
  ∀ {k : ℕ} (W : Geometry.Free.Model (Bool → ℝ) k) (v : Basis Bool ℝ (Bool → ℝ))
    (lc : c ≤ k) (_lm : m ≤ k) [MeasurableSpace W.L] [BorelSpace W.L]
    [MeasurableSpace W.G] [BorelSpace W.G] (ν : Measure W.G)
    [IsHaarMeasure ν] [SFinite ν] [ν.IsMulRightInvariant] [ν.IsInvInvariant],
    IsAddHaarMeasure (ν.map W.e.exp.symm) →
    let r := W.hom C lc (v.constr ℝ fun j => cond j Y X)
    let σ := weighted W.substitution v (fun j => cond j a b)
    let u := atHeight 1 (sampled W.e ν σ (f ∘ r) (hf.comp (W.cont _ _ _)))
    ∃ B : ℕ, High (Square μ) (ν.map W.e.exp.symm)
      ((D (stratifiedLaw W.H) (W.i (v false)) ^ (B+1)) u)

def PairRelation (m : ℕ) (X Y : L) (b a : ℝ) (f : G → Hilbert μ) (hf : Continuous f)
    (j : ℕ) (t : ℝ) : Prop :=
  ∀ {k : ℕ} (W : Geometry.Free.Model (Bool → ℝ) k) (v : Basis Bool ℝ (Bool → ℝ))
    (lc : c ≤ k) (_lm : m ≤ k) [MeasurableSpace W.L] [BorelSpace W.L]
    [MeasurableSpace W.G] [BorelSpace W.G] (ν : Measure W.G)
    [IsHaarMeasure ν] [SFinite ν] [ν.IsMulRightInvariant] [ν.IsInvInvariant],
    IsAddHaarMeasure (ν.map W.e.exp.symm) →
    let r := W.hom C lc (v.constr ℝ fun j => cond j Y X)
    let σ := weighted W.substitution v (fun j => cond j a b)
    let u := atHeight 1 (sampled W.e ν σ (f ∘ r) (hf.comp (W.cont _ _ _)))
    ∃ g : ℕ → ℝ, (t = 0 → g = 0) ∧ Relation W.H (ν.map W.e.exp.symm)
      (W.i (v false)) (fun l => (W.e.ad (W.i (v false)) ^ l) (W.i (v true))) b j (c+1) 0 g u

variable {C}
omit [IsProbabilityMeasure μ]

theorem LongLetter.power (h : LongLetter C m X Y b f hf) :
    PairPower C m X Y b (2*(b-1)) f hf := by
  intro k W v lc lm _ _ _ _ ν _ _ _ _ hν r σ u
  refine ⟨0,?_⟩
  rw [zero_add,pow_one]
  exact h W v lc lm ν hν

theorem PairRelation.pure {j : ℕ} (h : PairRelation C m X Y b a f hf j 0) :
    PairPower C m X Y b a f hf := by
  intro k W v lc lm _ _ _ _ ν _ _ _ _ hν r σ u
  obtain ⟨g,hg,hx⟩ := h W v lc lm ν hν
  refine ⟨j+1+c,?_⟩
  unfold Relation correction at hx
  simp only [hg rfl,Pi.zero_apply,zero_smul,Finset.sum_const_zero,Nat.zero_add] at hx
  rw [show atHeight (3-b) (0 : Family W.e μ) = 0 from map_zero (heightMap _ _ _),sub_zero,
    ← Nat.add_assoc] at hx
  exact hx

theorem maps_letter {α : Type*} [Fintype α] {k : ℕ} (C : CentralFiltration e c)
    (W : Geometry.Free.Model (α → ℝ) k) (v : Basis α ℝ (α → ℝ)) (lc : c ≤ k)
    (X : α → L) (w : α → ℝ) (pos : ∀ j, 0 < w j) (j : α) :
    Corresponds W.e (weighted W.substitution v w) (W.hom C lc (v.constr ℝ X))
      e (W.i (v j)) (X j) (w j) :=
  ⟨W.letter C lc v X j,fun n => (weighted_letters W.substitution v w pos).natural n j⟩

end Exterior

end QINilpotent.PaperI
