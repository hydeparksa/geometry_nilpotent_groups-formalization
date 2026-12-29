module

public import QINilpotent.PaperI.KernelRank.Open
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! The sum of the maximal-rank kernels is unchanged if one avoids the
zero set of a prescribed nonzero linear map. The same holds for all
preimages under a marking onto this sum. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Module Filter Topology


namespace Kernels

variable {Q U W V : Type*} [AddCommGroup Q] [Module ℝ Q]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ W]
    {B : Q →ₗ[ℝ] U →ₗ[ℝ] W} {q : Q}
variable {A : Type*} [AddCommGroup A] [Module ℝ A]

def pool (B : Q →ₗ[ℝ] U →ₗ[ℝ] W) : Submodule ℝ U :=
  ⨆ q, ⨆ (_ : Generic B q), (B q).ker

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ W] in
theorem Generic.ker_le (h : Generic B q) : (B q).ker ≤ pool B :=
  le_iSup_of_le q (le_iSup_of_le h le_rfl)

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ W] in
theorem pool_le {N : Submodule ℝ U}
    (h : ∀ q : Q, Generic B q → (B q).ker ≤ N) : pool B ≤ N :=
  iSup_le fun q => iSup_le (h q)

theorem generic_ext (B : Q →ₗ[ℝ] U →ₗ[ℝ] W)
    {z : Q →ₗ[ℝ] V} (zero : ∀ q, Generic B q → z q = 0) : z = 0 := by
  by_contra ne
  obtain ⟨q,h⟩ := generic_exists B
  obtain ⟨r,g,n⟩ := perturb ne q (Generic B) (h.along B)
  exact n (zero r g)

variable [FiniteDimensional ℝ V]

theorem pool_detection {z : Q →ₗ[ℝ] V} (nz : z ≠ 0) {x : U →ₗ[ℝ] V}
    (zero : ∀ q : Q, Generic B q → z q ≠ 0 → (B q).ker ≤ x.ker) :
    pool B ≤ x.ker := by
  refine pool_le fun q g => ?_
  by_contra h
  obtain ⟨r,⟨gr,hr⟩,n⟩ := perturb nz q
    (fun p => Generic B p ∧ ¬(B p).ker ≤ x.ker) (g.avoid h)
  exact hr (zero r gr n)

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ W] [FiniteDimensional ℝ V] in
theorem lift_range (P : A →ₗ[ℝ] U) :
    ∃ R : U →ₗ[ℝ] A, ∀ x ∈ P.range, P (R x) = x := by
  obtain ⟨r,hr⟩ := P.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict P)
  obtain ⟨R,hR⟩ := LinearMap.exists_extend r
  refine ⟨R,fun x hx => ?_⟩
  let y : P.range := ⟨x,hx⟩
  have E : R x = r y := LinearMap.congr_fun hR y
  rw [E]
  exact congrArg Subtype.val (LinearMap.congr_fun hr y)

theorem preimage_detection (P : A →ₗ[ℝ] U) (covers : P.range = pool B)
    {z : Q →ₗ[ℝ] V} (nz : z ≠ 0) {x : A →ₗ[ℝ] V}
    (zero : ∀ q : Q, Generic B q → z q ≠ 0 → ∀ a, P a ∈ (B q).ker → x a = 0) :
    x = 0 := by
  obtain ⟨R,hR⟩ := lift_range P
  have image : pool B ≤ (x.comp R).ker := by
    refine pool_detection nz fun q g n v hv => zero q g n (R v) ?_
    rwa [hR v (covers.symm ▸ g.ker_le hv)]
  obtain ⟨q,h⟩ := generic_exists B
  obtain ⟨r,gr,n⟩ := perturb nz q (Generic B) (h.along B)
  apply LinearMap.ext
  intro a
  have ha := LinearMap.mem_range_self P a
  have E : x (R (P a)) = 0 := image (covers ▸ ha)
  have D := zero r gr n (a-R (P a)) (by rw [map_sub,hR _ ha,sub_self]; exact Submodule.zero_mem _)
  rwa [map_sub,E,sub_zero] at D

end Kernels

end QINilpotent.PaperI
