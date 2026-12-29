module

public import QINilpotent.PaperI.CommutatorPower.Gauge

/-! The actual logarithmic increment is additive on rows killing the intrinsic derived algebra. -/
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
namespace Cocycle
variable {F : Cocycle μ G d}
variable {x y : Ω → M} {α β : L →ₗ[ℝ] Values M (Hilbert μ)}
    {N J : Submodule ℝ M}
variable (v : F.Velocity e θ) (r : F.Acts S) (strong : S.Strong) (hN : d.ideal N)
    (l : Dual ℝ M) (kill : ∀ z ∈ derived d N, l z = 0)
    {a : L} (h : ∀ᵐ ω ∂μ, rep (θ a) ω ∈ N)

include r D hN kill in
omit [IsProbabilityMeasure μ] [TopologicalSpace G] in
theorem Acts.inner_increment (g k : G)
    (hg : ∀ᵐ ω ∂μ, F.b g ω ∈ N) (hk : ∀ᵐ ω ∂μ, F.b k ω ∈ N) :
    F.row l (g*k) = F.row l g + S.T g (F.row l k) := by
  apply Lp.ext
  filter_upwards [F.row_ae l (g*k),F.row_ae l g,r g (F.row l k),F.rule g k,
    (F.mp g).quasiMeasurePreserving.ae_eq_comp (F.row_ae l k),
    Lp.coeFn_add (F.row l g) (S.T g (F.row l k)),hg,
    (F.mp g).quasiMeasurePreserving.ae hk] with ω a b c e f j x y
  rw [a,j,Pi.add_apply,b,c,f,e]
  have he := kill _ (D.product_mod hN.closedUnder (M := derived d N)
    (fun _ hx _ hy => ad_derived d hx hy) x y)
  rw [map_sub,map_add,sub_eq_zero] at he
  exact he

end Cocycle

end QINilpotent.PaperI.Scaling
