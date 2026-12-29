module

public import QINilpotent.PaperII.PeriodicTest.Vanish
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! The trace of the square of a non-zero integral diagonal operator cannot vanish in characteristic zero. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {F G : End K W} {x y : W}
attribute [local instance 100] LieRing.ofAssociativeRing

def IntegralWeights (F : End K W) : Prop :=
  Submodule.span K {x | ∃ n : ℤ, F x = (n:K) • x} = ⊤

theorem IntegralWeights.basis (h : IntegralWeights F) :
    ∃ (S : Set W) (b : Basis S K W), ∀ i, ∃ n : ℤ, F (b i) = (n:K) • b i := by
  obtain ⟨S,m,t,l⟩ := exists_linearIndependent K {x | ∃ n : ℤ, F x = (n:K) • x}
  have e : ⊤ ≤ Submodule.span K (range (Subtype.val : S → W)) := by
    rw [Subtype.range_val,t]
    exact h.ge
  exact ⟨S,Basis.mk l e,fun i => by rw [Basis.mk_apply]; exact m i.property⟩

theorem IntegralWeights.zero_of_trace [CharZero K] [FiniteDimensional K W]
    (h : IntegralWeights F) (z : LinearMap.trace K W (F * F) = 0) : F = 0 := by
  classical
  obtain ⟨S,b,m⟩ := h.basis
  have : Finite S := b.linearIndependent.finite
  let : Fintype S := Fintype.ofFinite S
  choose n e using m
  have t : LinearMap.trace K W (F * F) = ((∑ i, (n i)^2 : ℤ) : K) := by
    rw [LinearMap.trace_eq_matrix_trace K b,Matrix.trace,Int.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [LinearMap.toMatrix_apply,mul_apply_eq_comp,e,smul_smul,pow_two]
  have g : (∑ i, (n i)^2) = 0 := Int.cast_eq_zero.mp (t.symm.trans z)
  have f := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ Finset.univ) =>
    sq_nonneg (n i))).mp g
  apply b.ext
  intro i
  have u : n i = 0 := sq_eq_zero_iff.mp (f i (Finset.mem_univ _))
  rw [e,u,Int.cast_zero,zero_smul,LinearMap.zero_apply]

theorem IntegralWeights.image {U : Type*} [AddCommGroup U] [Module K U]
    (h : IntegralWeights F) {H : End K U} (f : W →ₗ[K] U) (s : Function.Surjective f)
    (e : ∀ x, H (f x) = f (F x)) : IntegralWeights H := by
  let S := {x | ∃ n : ℤ, F x = (n:K) • x}
  apply top_unique
  rw [← LinearMap.range_eq_top.mpr s,← Submodule.map_top]
  change Submodule.span K S = ⊤ at h
  rw [← h,Submodule.map_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨x,⟨n,t⟩,rfl⟩
  exact ⟨n,by rw [e,t,map_smul]⟩

end QINilpotent.PaperII.Serre
