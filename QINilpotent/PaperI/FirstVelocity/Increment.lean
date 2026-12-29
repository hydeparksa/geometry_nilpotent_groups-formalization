module

public import QINilpotent.PaperI.FirstVelocity.Log

/-! The first layer of the logarithm is an additive cocycle in the Hilbert space. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}

namespace Cocycle
variable (F : Cocycle μ G d)
variable {F} [IsProbabilityMeasure μ]
variable [IsTopologicalGroup H] {m : ℕ} {D : CentralFiltration d m} (Q : Split D)
    (v : F.Velocity e θ) (r : F.Acts S)

omit [TopologicalSpace G] [FiniteDimensional ℝ M] [IsTopologicalGroup H] in
theorem Acts.fixed (r : F.Acts S) (g : G) : S.T g (ones μ) = ones μ := by
  apply Lp.ext
  have hh : ⇑(ones μ) =ᵐ[μ] fun _ => 1 := Lp.coeFn_const 2 μ (1:ℝ)
  exact (r _ _).trans (((F.mp g).quasiMeasurePreserving.ae_eq_comp hh).trans hh.symm)

omit [IsProbabilityMeasure μ] [TopologicalSpace G] in
theorem Acts.increment (r : F.Acts S) (u : Dual ℝ M) (g k : G) :
    F.row (u.comp (Q.pr 0)) (g*k) =
      F.row (u.comp (Q.pr 0)) g + S.T g (F.row (u.comp (Q.pr 0)) k) := by
  have h (x y : M) : Q.pr 0 (d.product (x,y)) = Q.pr 0 x + Q.pr 0 y := by
    have hh := Q.first 1 (Q.dil 1 x) (Q.dil 1 y)
    rw [Q.prod_scale one_ne_zero,Q.dil_one,Q.dil_one,Q.dil_one] at hh
    exact hh
  let l := u.comp (Q.pr 0)
  apply Lp.ext
  filter_upwards [F.row_ae l (g*k),F.row_ae l g,r g (F.row l k),F.rule g k,
    (F.mp g).quasiMeasurePreserving.ae_eq_comp (F.row_ae l k),
    Lp.coeFn_add (F.row l g) (S.T g (F.row l k))] with ω a b c e f j
  change F.row l (g*k) ω = (F.row l g + S.T g (F.row l k)) ω
  rw [a,j,Pi.add_apply,b,c,f,e]
  simp only [Function.comp_apply,l,LinearMap.comp_apply,h,map_add]

end Cocycle

end QINilpotent.PaperI.Scaling
