module

public import QINilpotent.PaperI.TraceRows.Result
public import QINilpotent.PaperI.ReturnDrift.Box

/-! Paper I §11. Once the primitive is known, the undamped trace estimate holds on every list in the indicated subgroup. This includes the list with the time letter omitted. -/
@[expose] public section
namespace QINilpotent.PaperI.Traces
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

open Scaling Measure Estimates Transfer
open PaperII (Dilations Stratified)
open Areas (Bound BoxCost sample sample_cont paired shifted shifted_cont atHeight atHeight_apply)

variable {G L V ι : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {σ : DyadicLaw G} {w : ι → L} {a : ι → ℝ}
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} {x y : Hilbert μ} {f : G → Hilbert μ}
    {s : ℝ} {α : ι → Hilbert μ}

variable {H : Type*} [Group H] [TopologicalSpace H]
    {U : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ} {B : Submodule ℝ U}
    {J : Subgroup H} {A : Action H (Hilbert μ)}
    {u : Dual ℝ U → H → Hilbert μ} {cost : Dual ℝ U → H → ℝ≥0∞ → ℝ}
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [FiniteDimensional ℝ L] [IsProbabilityMeasure μ]
    [MeasurableSpace L] [BorelSpace L] (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    [IsInvInvariant ν] [Fintype ι]
    (H₀ : Stratified e δ i c) (v : Basis ι ℝ V)
    (l : Letters σ e (fun j => i (v j)) a)
    (hA : A.Strong) (P : Spatial A)
    {π : G →* H} (hp : Continuous π) (into : ∀ g, π g ∈ J)

include hν H₀ l hA P hp into in
theorem Result.all_lists (t : Result T B A J u cost) {x : Dual ℝ U} (hx : x ∈ mixed T B) :
    ∃ hf : Continuous (u x ∘ π), Tested (Square μ) (ν.map e.exp.symm) 1
      (sampled e ν σ (u x ∘ π) hf) := by
  obtain ⟨p,hp',he⟩ := t.primitive x hx
  have ha := pullStrong hA hp
  have h : Continuous (u x ∘ π) := by
    have eq : u x ∘ π = fun g => (pull A π).T g p - p :=
      funext fun g => (he _ (into g)).symm
    rw [eq]
    exact (ha p).sub continuous_const
  obtain ⟨_,_,r⟩ := l.shrinks H₀ v
  have b := r.tested_single ha (pullSpatial P π) (stratifiedLaw H₀) hν hp'
  refine ⟨h,fun K hK => ?_⟩
  obtain ⟨k,X,hX,m⟩ := b K hK
  refine ⟨k,X,hX,fun φ hs hc hφ n => ?_⟩
  have eq : sampled e ν σ (u x ∘ π) h n φ =
      paired ν (shifted σ (pull A π) p) (shifted_cont σ ha p) n φ := by
    let V := shifted σ (pull A π) p n
    have he' : (fun y => φ.val y • sample σ (u x ∘ π) n y) =
        fun y => φ.val y • V y - φ.val y • p := by
      funext y
      change φ.val y • u x (π (σ.act n y)) = _
      rw [← he _ (into _),smul_sub]
      rfl
    change (∫ y, φ.val y • sample σ (u x ∘ π) n y ∂ν) = ∫ y, φ.val y • V y ∂ν
    rw [he',integral_sub (pair_int ν V (shifted_cont σ ha p n) φ)
      (pair_int ν (fun _ => p) continuous_const φ),integral_smul_const]
    have hm : (∫ g, φ.val g ∂ν) = 0 := weight_cancel hν hc
    rw [hm,zero_smul,sub_zero]
  rw [eq]
  exact m φ hs hc hφ n

end QINilpotent.PaperI.Traces
