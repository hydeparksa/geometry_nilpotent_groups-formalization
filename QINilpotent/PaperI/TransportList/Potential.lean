module

public import QINilpotent.PaperI.TransportList.Scalar
public import QINilpotent.PaperI.ReturnFixed.Limit

/-! The negative average of a vector increment is linear in the reading. Its single-scale estimates use one physical derivative. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

open Transfer Returns

variable {Ω U A M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [AddCommGroup U] [Module ℝ U]
    [Group A] [MetricSpace A] [MeasurableSpace A] [BorelSpace A]
    [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ExpChart A M}
    (ν : Measure A) [IsHaarMeasure ν] (σ : DyadicLaw A) (φ : Kernel d)
    {V : A → Values U (Hilbert μ)} (hf : ∀ l, Continuous (fun x => V x l))

noncomputable def average (n : ℕ) : Values U (Hilbert μ) where
  toFun l := potential ν σ (hf l) φ n
  map_add' l m := by
    change -(∫ x, φ.val x • V (σ.act n x) (l+m) ∂ν) =
      -(∫ x, φ.val x • V (σ.act n x) l ∂ν) + -(∫ x, φ.val x • V (σ.act n x) m ∂ν)
    simp only [map_add,smul_add]
    rw [← neg_add]
    exact congrArg Neg.neg (integral_add (pair_int ν _ (sample_cont σ (hf l) n) φ)
      (pair_int ν _ (sample_cont σ (hf m) n) φ))
  map_smul' t l := by
    change -(∫ x, φ.val x • V (σ.act n x) (t • l) ∂ν) = t • -(∫ x, φ.val x • V (σ.act n x) l ∂ν)
    simp only [map_smul,smul_comm (φ.val _) t,integral_smul,smul_neg]

variable [FiniteDimensional ℝ M] [IsProbabilityMeasure μ] {a : ℝ} {f : A → Hilbert μ}

theorem potential_charge (hc : Continuous f) (box : BoxCost a (sample σ f)) :
    Charge a (potential ν σ hc φ) := by
  have h : Charge a (fun n => sampled d ν σ f hc n φ) := sampled_cost ν hc box φ
  exact (h.smul (-1)).congr fun _ => neg_one_smul _ _

variable [IsTopologicalGroup A] [IsInvInvariant ν] {α : Hilbert μ} {S : Action A (Hilbert μ)}
    {ι : Type*} {w : ι → M} (letters : Letters σ d w (fun _ => 1))
    (law : smoothLaw d) (hc : Continuous f) (add : Scaling.Additive S f)

include law letters add in
theorem error_charge (box : BoxCost a (sample σ f)) (mass : (∫ x, φ.val x ∂ν) = 1)
    (j : ι) (vel : HasDerivAt (fun t : ℝ => f (d.exp (t • w j))) α 0) :
    ∃ b : ℕ → Hilbert μ, Charge (a-1) (fun n => α - b n) ∧
      ∀ n, Generator S d (w j) (potential ν σ hc φ n) (b n) := by
  refine ⟨_,?_,generator_potential letters hc law add j mass vel⟩
  have h : Charge (a-1) (residual ν σ hc law (w j) 1 φ) :=
    (sampled_cost ν hc box (OrthogonalAction.diff law (w j) φ)).lowered 1
  exact h.congr fun _ => (sub_sub_cancel _ _).symm

end QINilpotent.PaperI.Transport
