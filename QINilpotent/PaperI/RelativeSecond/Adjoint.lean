module

public import QINilpotent.PaperI.Simultaneous.Theorem
public import QINilpotent.PaperI.ChangeMarking.Normalise

/-! The adjoint action and the logarithmic differential read on a two-step ideal quotient. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Geometry

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} (D : CentralFiltration d m)
    {N : Submodule ℝ M} (hN : d.ideal N)
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (p : M →ₗ[ℝ] W)
namespace Cocycle
include D

theorem ad_affine (x y : M)
    (kill : ∀ t : ℝ, p (d.ad x (d.Ad (d.exp (t • x)) y - y)) = 0) (t : ℝ) :
    p (d.Ad (d.exp (t • x)) y) = p y + t • p (d.ad x y) := by
  apply (evalEquiv ℝ W).injective
  apply LinearMap.ext
  intro l
  let q := (l.comp p).toContinuousLinearMap
  have der (s : ℝ) : HasDerivAt (fun r : ℝ => q (d.Ad (d.exp (r • x)) y))
      (q (d.ad x y)) s := by
    have eq := kill s
    rw [map_sub,map_sub,sub_eq_zero] at eq
    have he : q (d.ad x (d.Ad (d.exp (s • x)) y)) = q (d.ad x y) := congrArg l eq
    rw [← he]
    exact q.hasFDerivAt.comp_hasDerivAt _ (ExpChart.Ad_deriv D.smooth _ _ _)
  change l (p _) = l (p y + t • _)
  rw [map_add l,map_smul l]
  simpa only [zero_smul,d.zero,d.Ad_one] using! primitive_constant der t

include hN
variable (kill : ∀ x ∈ N, ∀ z ∈ derived d N, p (d.ad x z) = 0)
include kill

theorem dexp_two {x y : M} (hx : x ∈ N) (hy : y ∈ N) :
    p (d.dexp x y) = p y - (1/2:ℝ) • p (d.ad x y) := by
  have he (t : ℝ) : p (d.Ad (d.exp (t • -x)) y) = p y + t • -p (d.ad x y) := by
    rw [ad_affine D p (-x) y (fun s => kill _ (N.neg_mem hx) _
      (D.Ad_mod hN.closedUnder (fun _ a _ b => ad_derived d a b) (N.neg_mem hx) hy s)) t,
      map_neg d.ad,show (-d.ad x) y = -(d.ad x y) from rfl,map_neg p]
  apply (evalEquiv ℝ W).injective
  apply LinearMap.ext
  intro l
  let q := (l.comp p).toContinuousLinearMap
  have der (s : ℝ) : HasDerivAt (fun r : ℝ => q (d.dexp (r • x) (r • y)))
      (q y + s • -q (d.ad x y)) s := by
    have eq : q (d.Ad (d.exp (s • -x)) y) = q y + s • -q (d.ad x y) := by
      simpa only [map_add,map_smul,map_neg] using! congrArg l (he s)
    rw [← eq]
    exact q.hasFDerivAt.comp_hasDerivAt _ (ExpChart.dexp_variation D.smooth _ _ _)
  change l (p _) = l (p y - (1/2:ℝ) • p _)
  rw [map_sub l,map_smul l]
  simpa only [one_smul,zero_smul,map_zero,zero_add,one_pow,smul_neg,sub_eq_add_neg]
    using! primitive_linear der 1

theorem psi_two {x y : M} (hx : x ∈ N) (hy : y ∈ N) :
    p (d.psi x y) = p y + (1/2:ℝ) • p (d.ad x y) := by
  have h := dexp_two D hN p kill hx (psi_mem D hN x hy)
  have he := kill _ hx _ (psi_derived D hN hx hy)
  rw [map_sub,map_sub,sub_eq_zero] at he
  rw [ExpChart.dexp_psi D.smooth,← he] at h
  exact (sub_eq_iff_eq_add.mp h.symm)

end Cocycle

end QINilpotent.PaperI.Scaling
