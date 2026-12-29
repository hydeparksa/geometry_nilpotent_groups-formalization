module

public import QINilpotent.PaperI.Attainment.Mean

/-! The orbit derivative of the logarithm of the relative gauge. -/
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
variable [IsTopologicalGroup H] {m : ℕ} (D : CentralFiltration d m)
variable [IsProbabilityMeasure μ]
variable [IsTopologicalGroup G] [FiniteDimensional ℝ L] {c : ℕ} (C : CentralFiltration e c)
namespace Cocycle
variable {F : Cocycle μ G d}
variable {x y : Ω → M} {α β : L →ₗ[ℝ] Values M (Hilbert μ)}
    {N J : Submodule ℝ M}

omit [IsProbabilityMeasure μ] [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    [TopologicalSpace G] [FiniteDimensional ℝ M] in
theorem between_deriv (law : smoothLaw d) (z u v : M) :
    HasDerivAt (fun t : ℝ => changeLog d (((0:M),z,(0:M)) + t • (u,(0:M),v)))
      (d.ad z u + d.psi z (v-u)) 0 := by
  have line (a : M) : d.leftVelocity (fun t : ℝ => d.exp (t • a)) a 0 := by
    simpa only [ExpChart.leftVelocity,zero_smul,d.zero,inv_one,one_mul,d.exp.symm_apply_apply,
      one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const a
  have hh := ExpChart.relative_velocity law (line u) ((line v).translate (d.exp z))
  simpa only [changeLog,Prod.mk_add_mk,Prod.smul_mk,smul_zero,add_zero,zero_add,
    ExpChart.product,d.neg,d.exp.apply_symm_apply,zero_smul,d.zero,inv_one,one_mul,mul_one,
    d.exp.symm_apply_apply,mul_assoc] using hh

omit [IsProbabilityMeasure μ] [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    [TopologicalSpace G] [FiniteDimensional ℝ M] [IsTopologicalGroup H] in
theorem between_eq (F : Cocycle μ G d) (x y : Ω → M) (g : G) (ω : Ω) :
    changeLog d (F.adjust x g ω,d.relative (x ω) (y ω),F.adjust y g ω) =
      d.relative (x (F.shift g ω)) (y (F.shift g ω)) := by
  apply d.exp.injective
  simp only [adjust,change_exp,d.exp_relative]
  group

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem Twisted.between (Q : Split D) (s : F.Twisted e x α) (t : F.Twisted e y β)
    {z : Ω → M} (hz : HasMoments μ z) (ez : z =ᵐ[μ] fun ω => d.relative (x ω) (y ω))
    (a : L) : Rate μ (fun r ω => z (F.shift (e.exp (r • a)) ω)) z
      (fun ω => d.ad (z ω) (rep (α a) ω) + d.psi (z ω) (rep (β a) ω - rep (α a) ω)) := by
  have h := ((s a).pair ((Rate.fixed hz).pair (t a))).chain (change_poly Q)
    (u := fun ω => d.ad (z ω) (rep (α a) ω) + d.psi (z ω) (rep (β a) ω - rep (α a) ω))
    (Eventually.of_forall fun ω => between_deriv D.smooth _ _ _)
  apply h.congr _ _ (ae_eq_refl _)
  · intro r
    filter_upwards [ez,(F.mp (e.exp (r • a))).quasiMeasurePreserving.ae_eq_comp ez] with ω hw he
    rw [hw,F.between_eq]
    exact he.symm
  · exact Eventually.of_forall fun _ => by simp [changeLog,ExpChart.product,d.zero]

end Cocycle

end QINilpotent.PaperI.Scaling
