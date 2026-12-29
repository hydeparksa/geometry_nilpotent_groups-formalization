module

public import QINilpotent.PaperI.OuterGraded.Adjoint

/-! The curvature term lies in the intrinsic commutator ideal. This gives intertwining on generators. -/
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
variable [IsTopologicalGroup H] {m : ℕ}
variable [IsProbabilityMeasure μ]
namespace Cocycle
variable {F : Cocycle μ G d} (v : F.Velocity e θ)
variable {N : Submodule ℝ M} {U : Submodule ℝ L} {J : Subgroup G} {K : Subgroup H}
    (mJ : e.matches J U) (mK : d.matches K N)
    (h : ∀ g : J, ∀ᵐ ω ∂μ, F.b g.val ω ∈ N)

variable [IsTopologicalGroup G] [FiniteDimensional ℝ L] {c : ℕ}
    (C : CentralFiltration e c) (D : CentralFiltration d m)
    (P : Split (restrict C mJ)) (Q : Split (restrict D mK))
variable (hu : e.ideal U) (hn : d.ideal N)
    (A : L →ₗ[ℝ] M) (hA : ∀ x ∈ U, A x ∈ N)
    (hc : ∀ x y, A (e.ad x y) - d.ad (A x) (A y) ∈ derived d N)

include hA hc

omit [FiniteDimensional ℝ L] in
theorem action_first (x : L) (y : U) :
    innerFirst D mK Q (A (act hu x y).val) =
      outer D mK hn Q (A x) (innerFirst D mK Q (A y.val)) := by
  have he := innerFirst_kill D mK Q _ (hc x y.val)
  rw [map_sub,sub_eq_zero] at he
  rw [act_apply,he,innerFirst,LinearMap.comp_apply,LinearMap.comp_apply,
    outer_pr D mK hn Q _ (show back N (A y.val) ∈ series (restrict D mK) 0 from Submodule.mem_top)]
  apply congrArg (Q.pr 0)
  apply Subtype.ext
  rw [back_val (hn _ (hA _ y.property)),act_apply,back_val (hA _ y.property)]

theorem outer_intertwine {Φ : U →L[ℝ] N}
    (br : ∀ x y, Φ (P.br 0 x y) = Q.br 0 (Φ x) (Φ y))
    (hf : ∀ x : U, Φ (P.pr 0 x) = innerFirst D mK Q (A x.val)) (x : L) (y : U) :
    Φ (outer C mJ hu P x y) = outer D mK hn Q (A x) (Φ y) := by
  refine (act_derives C mJ hu x).intertwine P Q (act_derives D mK hn (A x)) Φ br ?_ y
  intro z
  rw [hf,hf]
  exact action_first mK D Q hu hn A hA hc x z

end Cocycle

end QINilpotent.PaperI.Scaling
