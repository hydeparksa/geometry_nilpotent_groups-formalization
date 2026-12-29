module

public import QINilpotent.PaperI.VelocityMC.Rebasing

/-! The scalar logarithm at any fixed endpoint belongs to the domain of every generator. -/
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
variable [IsTopologicalGroup H] {m : ℕ} {D : CentralFiltration d m} (Q : Split D)
variable [IsProbabilityMeasure μ]
namespace Cocycle
variable {F : Cocycle μ G d} (v : F.Velocity e θ)
variable (r : F.Acts S) (strong : S.Strong)
variable [IsTopologicalGroup G]

noncomputable def Velocity.remainder (Q : Split D) (v : F.Velocity e θ) (l : Dual ℝ M)
    (b : L) (g : G) : Hilbert μ :=
  ((v.residual_moments Q b g).linear l 2 (by simp)).toLp _

theorem Velocity.remainder_ae (l : Dual ℝ M) (b : L) (g : G) :
    ⇑(v.remainder Q l b g) =ᵐ[μ] fun ω => l (F.residual e θ b g ω) := MemLp.coeFn_toLp _

include r

theorem Velocity.graph (l : Dual ℝ M) (b : L) (g : G) :
    S.HasD e (e.Ad g b) (F.row l g)
      (S.T g (θ b l) - θ (e.Ad g b) l + v.remainder Q l b g) := by
  unfold Cuts.Action.HasD
  refine ((v.rebased Q g b).linear l).origin (fun t => (r _ _).trans
    ((F.mp _).quasiMeasurePreserving.ae_eq_comp (F.row_ae l g))) ?_
  filter_upwards [Lp.coeFn_add (S.T g (θ b l) - θ (e.Ad g b) l) (v.remainder Q l b g),
    Lp.coeFn_sub (S.T g (θ b l)) (θ (e.Ad g b) l),v.remainder_ae Q l b g,
    r.shift_real (θ b) g l,rep_real (θ (e.Ad g b)) l] with ω hs hd hr hy hx
  change S.T g (θ b l) ω = _ at hy
  rw [hs,Pi.add_apply,hd,Pi.sub_apply,hr,hy,hx,map_add,map_sub]

end Cocycle

end QINilpotent.PaperI.Scaling
