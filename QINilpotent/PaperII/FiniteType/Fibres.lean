module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-! Paper II §2, red:module. The commutative argument is used twice,
for the abelian quotient and for the central last layer. Work with the
algebra of operators on the module itself. Its action is faithful, so
Nakayama's lemma gives a nonzero fibre at every maximal ideal. -/
@[expose] public section
namespace QINilpotent.PaperII.FiniteType
open Module

variable {A M : Type*} [CommRing A] [Algebra ℂ A]
    [AddCommGroup M] [Module ℂ M] [Module A M] [IsScalarTower ℂ A M]

/-- The subspace to be killed at an ideal of the acting algebra. -/
def relations (I : Ideal A) (M : Type*) [AddCommGroup M] [Module ℂ M] [Module A M]
    [IsScalarTower ℂ A M] : Submodule ℂ M :=
  (I • (⊤ : Submodule A M)).restrictScalars ℂ

theorem relations_ne_top [FaithfulSMul A M] [Module.Finite A M]
    {I : Ideal A} (hI : I ≠ ⊤) : relations I M ≠ ⊤ := by
  intro eq
  have full : (⊤ : Submodule A M) ≤ I • (⊤ : Submodule A M) := by
    intro x _
    exact (show x ∈ relations I M by rw [eq]; exact Submodule.mem_top)
  obtain ⟨r,hr,h⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I ⊤
      Module.Finite.fg_top full
  have zero : r = 0 := eq_of_smul_eq_smul (α := M) fun x => (h x Submodule.mem_top).trans
    (zero_smul _ _).symm
  apply hI
  apply (Ideal.eq_top_iff_one I).mpr
  simpa [zero] using I.neg_mem hr

theorem residue [Algebra.FiniteType ℂ A] (I : Ideal A) [I.IsMaximal] (a : A) :
    ∃ c : ℂ, a - algebraMap ℂ A c ∈ I := by
  let _ := Ideal.Quotient.field I
  have := finite_of_finite_type_of_isJacobsonRing ℂ (A ⧸ I)
  obtain ⟨c,hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ)).2
    (Ideal.Quotient.mk I a)
  exact ⟨c,Ideal.Quotient.eq.mp hc.symm⟩

theorem scalar_on_fibre {I : Ideal A} {a : A} {c : ℂ}
    (h : a - algebraMap ℂ A c ∈ I) (x : M) :
    (relations I M).mkQ (a • x) = c • (relations I M).mkQ x := by
  rw [← map_smul,← sub_eq_zero,← map_sub,← LinearMap.mem_ker,Submodule.ker_mkQ]
  rw [← IsScalarTower.algebraMap_smul A c x,← sub_smul]
  exact Submodule.smul_mem_smul h (show x ∈ (⊤ : Submodule A M) from Submodule.mem_top)

theorem finite_fibre [Algebra.FiniteType ℂ A] [Module.Finite A M]
    (I : Ideal A) [I.IsMaximal] : FiniteDimensional ℂ (M ⧸ relations I M) := by
  let q := (relations I M).mkQ
  obtain ⟨s,hs,gen⟩ := Submodule.fg_def.mp (Module.Finite.fg_top (R := A) (M := M))
  refine ⟨Submodule.fg_def.mpr ⟨q '' s,hs.image q,top_unique ?_⟩⟩
  intro z hz
  clear hz
  obtain ⟨x,rfl⟩ := (relations I M).mkQ_surjective z
  have hx : x ∈ Submodule.span A s := by rw [gen]; exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x,hx,rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    obtain ⟨c,hc⟩ := residue I a
    rw [scalar_on_fibre hc]
    exact Submodule.smul_mem _ c hx

/-- If every generator vanishes in every residue field, the algebra
is finite dimensional. We use the Jacobson form of the Nullstellensatz. -/
theorem finite_of_vanishing {s : Set A} (hs : s.Finite) (gen : Algebra.adjoin ℂ s = ⊤)
    (vanish : ∀ I : Ideal A, I.IsMaximal → s ⊆ I) : FiniteDimensional ℂ A := by
  have : Algebra.FiniteType ℂ A := ⟨Subalgebra.fg_def.mpr ⟨s,hs,gen⟩⟩
  have := isJacobsonRing_of_finiteType (A := ℂ) (B := A)
  have integral (a : A) (ha : a ∈ s) : IsIntegral ℂ a := by
    have mem : a ∈ (⊥ : Ideal A).radical := by
      rw [Ideal.radical_eq_jacobson]
      exact Ideal.mem_sInf.mpr fun I hi => vanish I hi.2 ha
    obtain ⟨n,hn⟩ := mem
    have zero : a ^ n = 0 := hn
    apply IsIntegral.of_pow (n := n+1) (Nat.succ_pos n)
    rw [pow_succ,zero,zero_mul]
    exact isIntegral_zero
  have hf := Algebra.finite_adjoin_of_finite_of_isIntegral hs integral
  rw [gen] at hf
  let e := (Subalgebra.topEquiv (R := ℂ) (A := A)).toLinearEquiv
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

end QINilpotent.PaperII.FiniteType
