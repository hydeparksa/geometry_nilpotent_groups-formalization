module

public import QINilpotent.PaperI.MarkRows.LinearMean

/-! Centring and the vanishing mean of a derivative, in the linear field convention. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {Ω : Type u} {U V W : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
variable [IsFiniteMeasure μ] [FiniteDimensional ℝ U]
variable {G : Type*} [Group G] {S : Action G (Hilbert μ)}

theorem Realises.integral {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {p : Values Y (Hilbert μ)} {x : Ω → Y} (h : Realises p x) :
    (∫ ω, x ω ∂μ) = mean μ p := by
  apply (evalEquiv ℝ Y).injective
  apply LinearMap.ext
  intro f
  change f _ = f (mean μ p)
  rw [h.row_mean,mean_apply]

theorem Stationary.iff_centred (hS : Stationary S) (p : Values U (Hilbert μ)) :
    Centred S p ↔ mean μ p = 0 := by
  constructor
  · intro hp
    apply (evalEquiv ℝ U).injective
    apply LinearMap.ext
    intro f
    change f (mean μ p) = f 0
    rw [mean_apply,map_zero]
    exact (Submodule.mem_orthogonal _ _).mp (hp f) _
      ((Space.mem_fixed _ _).mpr (fun g _ => hS.fixed g))
  · intro hz f
    apply (Submodule.mem_orthogonal _ _).mpr
    intro z h
    obtain ⟨t,rfl⟩ := hS.ergodic z h
    rw [real_inner_smul_left,← mean_apply,hz,map_zero,mul_zero]

theorem Stationary.D_zero (hS : Stationary S) [TopologicalSpace G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {a : L}
    {p q : Values U (Hilbert μ)} (hd : ∀ f, S.HasD e a (q f) (p f)) :
    mean μ p = 0 := by
  apply (evalEquiv ℝ U).injective
  apply LinearMap.ext
  intro f
  change f (mean μ p) = f 0
  rw [mean_apply,hS.derivative (hd f),map_zero]

theorem pair_const (β : U →ₗ[ℝ] U →ₗ[ℝ] W)
    {p : Values U (Hilbert μ)} (hp : mean μ p = 0) (v : U) :
    pair β p (simple v (ones μ)) = 0 := by
  simp only [pair_formula,simple_apply,real_inner_smul_right,
    fun f => real_inner_comm (ones μ) (p f),← mean_apply,hp,map_zero,mul_zero,
    zero_smul,Finset.sum_const_zero]

end QINilpotent.PaperI.Mark
