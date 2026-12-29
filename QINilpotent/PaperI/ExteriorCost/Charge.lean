module

public import QINilpotent.PaperI.ExteriorChain.Instance
public import QINilpotent.PaperI.TransportList.Scalar
public import QINilpotent.PaperI.ListInside.Shifted
public import QINilpotent.PaperI.PowerPhysical.Identify

/-! Costs of physical fields on a fixed list. Keeping the continuity
proof in each estimate allows the products to be formed in the Hilbert space. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open Cuts Mark Scaling Areas Transfer
variable {Ω G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] {S : Action G (Hilbert μ)} {A L : Type*} [Group A] [MetricSpace A]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart A L}
    [MeasurableSpace A] [BorelSpace A] [MeasurableSpace L]
    {ν : Measure A} [IsHaarMeasure ν] {σ : DyadicLaw A}
    {r : A →* G} {u v d : ℝ} {f g : G → Hilbert μ}

def Charge (e : ExpChart A L) (ν : Measure A) [IsHaarMeasure ν]
    (σ : DyadicLaw A) (r : A →* G) (d : ℝ) (f : G → Hilbert μ) : Prop :=
  ∃ h : ∀ n, Continuous (sample σ (f ∘ r) n),
    High (Square μ) (ν.map e.exp.symm) (atHeight d (paired (e := e) ν _ h))

namespace Charge

theorem add (h : Charge e ν σ r d f) (j : Charge e ν σ r d g) :
    Charge e ν σ r d (f+g) := by
  obtain ⟨hf,h⟩ := h
  obtain ⟨hg,j⟩ := j
  refine ⟨fun n => (hf n).add (hg n),?_⟩
  erw [paired_add hf hg,atHeight_add]
  exact h.add (squareCosts μ) j

theorem smul (h : Charge e ν σ r d f) (a : ℝ) : Charge e ν σ r d (a • f) := by
  obtain ⟨hf,h⟩ := h
  refine ⟨fun n => (hf n).const_smul a,?_⟩
  erw [paired_smul hf (fun _ => a)]
  change High _ _ (atHeight d (a • _))
  rw [atHeight_smul]
  exact h.smul (squareCosts μ) a

theorem sum {ι : Type*} [Fintype ι] {f : ι → G → Hilbert μ}
    (h : ∀ i, Charge e ν σ r d (f i)) : Charge e ν σ r d (∑ i, f i) := by
  choose hF h using h
  have he (n : ℕ) : sample σ ((∑ i, f i) ∘ r) n =
      fun x => ∑ i, sample σ (f i ∘ r) n x := by
    funext x
    simp [sample]
  refine ⟨fun n => by rw [he]; exact continuous_finsetSum _ fun i _ => hF i n,?_⟩
  rw [paired_congr (U := fun n x => ∑ i, sample σ (f i ∘ r) n x)
    (hU := fun n => continuous_finsetSum _ fun i _ => hF i n) (fun n => congrFun (he n)),
    paired_sum _ hF,atHeight_sum]
  exact High.sum (squareCosts μ) _ (fun j _ => h j)

theorem pull [TopologicalSpace G] (h : Charge e ν σ r d f) (hr : Continuous r)
    (hf : Continuous f) :
    High (Square μ) (ν.map e.exp.symm) (atHeight d
      (pulled (d' := e) ν (fun n => r ∘ σ.act n) (fun _ => hr.comp (σ.cont _)) hf)) :=
  h.choose_spec

theorem product [IsProbabilityMeasure μ] (hf : Areas.Regular (f ∘ r))
    (hg : Areas.Regular (g ∘ r))
    (b : BoxCost u (sample σ (f ∘ r))) (c : BoxCost v (sample σ (g ∘ r))) (lt : u+v < d) :
    Charge e ν σ r d (fun x => Areas.product (f x) (g x)) := by
  have p : BoxCost (u+v) (sample σ ((fun x => Areas.product (f x) (g x)) ∘ r)) :=
    fun B hB => (b _ hB).product (c _ hB)
  exact ⟨_,((p.weak ν (sample_cont σ (hf.product hg).continuous)).strict _ lt).high⟩

end Charge

end Exterior

end QINilpotent.PaperI
