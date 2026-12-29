module

public import QINilpotent.PaperI.ScaleTheorem.Small

/-! The full vector estimate in the first layer, also for exponents below one. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ExpChart H M}

variable [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace G] [IsTopologicalGroup G] {e : ExpChart G L}
    {m : ℕ} {D : CentralFiltration d m}
    [FiniteDimensional ℝ M] [IsProbabilityMeasure μ]

namespace Cocycle
variable (F : Cocycle μ G d) {c : ℕ} {C : CentralFiltration e c}
    (P : Split C) (Q : Split D)
variable [FiniteDimensional ℝ L]
variable (A : L →ₗ[ℝ] M)
variable (S : Action G (Hilbert μ)) (η : Dual ℝ M → L →ₗ[ℝ] Hilbert μ)
variable {F P Q A S η} (v : F.FirstVelocity P Q A S η)
namespace FirstVelocity
include v

theorem vector_little (strong : S.Strong) {B : Set G} (hB : IsCompact B)
    (p : ℝ≥0∞) (ht : p ≠ ∞) :
    Small B (fun g => lpNorm (fun ω => Q.pr 0 (F.b g ω) - A (e.exp.symm g)) p μ) := by
  let R (g : G) (ω : Ω) := Q.pr 0 (F.b g ω) - A (e.exp.symm g)
  have m (g : G) : HasMoments μ (R g) := ((F.moments g).linear _).sub (.const _)
  let a := finBasis ℝ M
  let w (i : Fin (finrank ℝ M)) (g : G) (ω : Ω) := a.coord i (R g ω) • a i
  have hw (i : Fin (finrank ℝ M)) (g : G) : HasMoments μ (w i g) :=
    ((m g).linear (a.coord i)).smul (.const _)
  let q := max 1 p
  have tq : q ≠ ∞ := (max_lt (by simp : (1:ℝ≥0∞) < ∞) (lt_top_iff_ne_top.mpr ht)).ne
  have h (i : Fin (finrank ℝ M)) : Small B (fun g => lpNorm (w i g) q μ) := by
    have hh := v.sublinear strong (a.coord i) B hB q (le_max_left _ _) tq
    let T := (LinearMap.toSpanSingleton ℝ M (a i)).toContinuousLinearMap
    have ha := hh.image (F.defect_mem Q e A _) tq T
    have eq (g : G) : w i g = fun ω => T (F.defect Q e A (a.coord i) g ω) := by
      funext ω
      simp only [w,R,map_sub]
      rfl
    simp only [eq]
    exact ha
  have eq (g : G) (ω : Ω) : ∑ i, w i g ω = R g ω := a.sum_repr _
  intro ε he
  have hh := Small.sum Finset.univ h hw (le_max_left _ _) tq ε he
  simp only [eq] at hh
  filter_upwards [hh] with n hn g hg
  exact (mono (le_max_right _ _) (m g _ tq)).trans (hn g hg)

end FirstVelocity
end Cocycle

end QINilpotent.PaperI.Scaling
