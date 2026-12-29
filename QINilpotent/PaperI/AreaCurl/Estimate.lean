module

public import QINilpotent.PaperI.AreaCritical.Theorem
public import QINilpotent.PaperI.LoopEquations.Paid

/-! A joint square estimate on a pair of densities. The two coefficients below are the heights remaining after the physical lengths have been removed. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {Ω G L V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    {H : Stratified e δ i c} {σ : DyadicLaw G} [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [IsFiniteMeasureOnCompacts ν] [MeasurableSpace L]
    {Y Z : L} {s d : ℝ} {F K F' K' : G → Ω → ℝ}


def Curl (H : Stratified e δ i c) (ν : Measure G) [IsFiniteMeasureOnCompacts ν]
    (σ : DyadicLaw G) (μ : Measure Ω) (Y Z : L) (s d : ℝ)
    (F K : G → Ω → ℝ) : Prop :=
  ∃ A B : ℕ → G → Hilbert μ, ∃ hc : ∀ n, Continuous (A n), ∃ hb : ∀ n, Continuous (B n),
    (∀ n g, ⇑(A n g) =ᵐ[μ] F (σ.act n g)) ∧ (∀ n g, ⇑(B n g) =ᵐ[μ] K (σ.act n g)) ∧
    High (Square μ) (ν.map e.exp.symm)
      (D (stratifiedLaw H) Z (atHeight s (paired ν A hc)) -
       D (stratifiedLaw H) Y (atHeight d (paired ν B hb)))

namespace Curl

theorem congr (h : Curl H ν σ μ Y Z s d F K) (a : ∀ g, F g =ᵐ[μ] F' g)
    (b : ∀ g, K g =ᵐ[μ] K' g) : Curl H ν σ μ Y Z s d F' K' := by
  obtain ⟨A,B,hc,hb,u,v,p⟩ := h
  exact ⟨A,B,hc,hb,fun n g => (u n g).trans (a _),fun n g => (v n g).trans (b _),p⟩

theorem add (h : Curl H ν σ μ Y Z s d F K) (k : Curl H ν σ μ Y Z s d F' K') :
    Curl H ν σ μ Y Z s d (fun g ω => F g ω + F' g ω) (fun g ω => K g ω + K' g ω) := by
  obtain ⟨A,B,hc,hb,u,v,p⟩ := h
  obtain ⟨A',B',hc',hb',u',v',p'⟩ := k
  refine ⟨fun n g => A n g + A' n g,fun n g => B n g + B' n g,fun n => (hc n).add (hc' n),
    fun n => (hb n).add (hb' n),fun n g => (Lp.coeFn_add _ _).trans ((u n g).add (u' n g)),
    fun n g => (Lp.coeFn_add _ _).trans ((v n g).add (v' n g)),?_⟩
  rw [paired_add hc hc',paired_add hb hb',atHeight_add,atHeight_add,map_add,map_add]
  convert p.add (squareCosts μ) p' using 1
  abel

theorem mul (h : Curl H ν σ μ Y Z s d F K) (r : ℝ) :
    Curl H ν σ μ Y Z s d (fun g ω => r * F g ω) (fun g ω => r * K g ω) := by
  obtain ⟨A,B,hc,hb,u,v,p⟩ := h
  refine ⟨fun n g => r • A n g,fun n g => r • B n g,
    fun n => (hc n).const_smul r,fun n => (hb n).const_smul r,fun n g => ?_,fun n g => ?_,?_⟩
  · filter_upwards [Lp.coeFn_smul r (A n g),u n g] with ω a b
    rw [a,Pi.smul_apply,smul_eq_mul,b]
  · filter_upwards [Lp.coeFn_smul r (B n g),v n g] with ω a b
    rw [a,Pi.smul_apply,smul_eq_mul,b]
  · erw [paired_smul hc (fun _ => r),paired_smul hb (fun _ => r)]
    change High (Square μ) _
      (D (stratifiedLaw H) Z (atHeight s (r • paired ν A hc)) -
       D (stratifiedLaw H) Y (atHeight d (r • paired ν B hb)))
    rw [atHeight_smul,atHeight_smul,map_smul,map_smul]
    have he := p.smul (squareCosts μ) r
    rw [smul_sub] at he
    exact he

theorem sub (h : Curl H ν σ μ Y Z s d F K) (k : Curl H ν σ μ Y Z s d F' K') :
    Curl H ν σ μ Y Z s d (fun g ω => F g ω - F' g ω) (fun g ω => K g ω - K' g ω) :=
  (h.add (k.mul (-1))).congr (fun _ => Eventually.of_forall fun _ => by ring)
    (fun _ => Eventually.of_forall fun _ => by ring)

end Curl

end QINilpotent.PaperI.Areas
