module

public import QINilpotent.PaperI.ExteriorShear.Action

/-! Two elementary extension arguments. The second avoids a choice
of complements by applying the annihilator of an intersection. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Module Filter Topology


namespace Exterior
open Mark Detection Scaling Loops
variable {M U : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup U] [Module ℝ U]

theorem separate [FiniteDimensional ℝ U] {x : Dual ℝ U} {E : Submodule ℝ (Dual ℝ U)}
    (out : x ∉ E) : ∃ v, x v = 1 ∧ ∀ z ∈ E, z v = 0 := by
  have hn : x ∉ E.dualCoannihilator.dualAnnihilator := by
    rwa [Subspace.dualCoannihilator_dualAnnihilator_eq]
  rw [Submodule.mem_dualAnnihilator] at hn
  push Not at hn
  obtain ⟨v,hv,hx⟩ := hn
  exact ⟨(x v)⁻¹ • v,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hx],fun z hz => by
    rw [map_smul,(Submodule.mem_dualCoannihilator v).mp hv z hz,smul_zero]⟩

theorem extend (E F : Submodule ℝ M) (f : Dual ℝ M)
    (h : ∀ z ∈ E, z ∈ F → f z = 0) :
    ∃ φ : Dual ℝ M, (∀ z ∈ E, φ z = f z) ∧ ∀ z ∈ F, φ z = 0 := by
  have h₀ : f ∈ (E ⊓ F).dualAnnihilator := (Submodule.mem_dualAnnihilator _).mpr
    fun z hz => h _ hz.1 hz.2
  rw [Subspace.dualAnnihilator_inf_eq,Submodule.mem_sup] at h₀
  obtain ⟨g,hg,φ,hφ,rfl⟩ := h₀
  exact ⟨φ,fun z hz => by rw [LinearMap.add_apply,
    (Submodule.mem_dualAnnihilator _).mp hg z hz,zero_add],(Submodule.mem_dualAnnihilator _).mp hφ⟩

variable (E J : Submodule ℝ M) (y : M →ₗ[ℝ] Dual ℝ U)
    (R : End ℝ M) (x : Dual ℝ U)

noncomputable def subspace (k : ℕ) : Submodule ℝ (Dual ℝ U) :=
  (J ⊓ E.map (R ^ k)).map y

theorem last_space (nil : IsNilpotent R) (ne : x ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ x ∉ subspace E J y R (k+1) ∧
      (2 ≤ k → x ∈ subspace E J y R k) := by
  classical
  have out : ∃ m : ℕ, 2 ≤ m ∧ x ∉ subspace E J y R m := by
    obtain ⟨j,hj⟩ := nil
    refine ⟨j+2,by omega,?_⟩
    rintro ⟨z,⟨_,u,_,rfl⟩,rfl⟩
    rw [pow_add,hj,zero_mul,LinearMap.zero_apply,map_zero] at ne
    exact ne rfl
  obtain ⟨h₁,h₂⟩ := Nat.find_spec out
  refine ⟨Nat.find out-1,by omega,by rwa [Nat.sub_add_cancel (by omega)],fun h => ?_⟩
  exact by_contra fun hp => Nat.find_min out (by omega : Nat.find out-1 < Nat.find out) ⟨h,hp⟩

theorem select [FiniteDimensional ℝ U] (nil : IsNilpotent R) (ne : x ≠ 0) :
    ∃ (k : ℕ) (v : U) (φ : Dual ℝ M), 1 ≤ k ∧ x v = 1 ∧
      (∀ z ∈ J, φ z = y z v) ∧ (∀ z ∈ E, φ ((R ^ (k+1)) z) = 0) ∧
      (2 ≤ k → ∃ z ∈ E, (R ^ k) z ∈ J ∧ y ((R ^ k) z) = x) := by
  obtain ⟨k,hk,out,inside⟩ := last_space E J y R x nil ne
  obtain ⟨v,hv,zero⟩ := separate out
  obtain ⟨φ,hφ,kill⟩ := extend J (E.map (R ^ (k+1))) (y.flip v)
    (fun z hz he => zero (y z) ⟨z,⟨hz,he⟩,rfl⟩)
  refine ⟨k,v,φ,hk,hv,hφ,fun z hz => kill _ ⟨z,hz,rfl⟩,fun h => ?_⟩
  obtain ⟨w,⟨hw,z,hz,rfl⟩,he⟩ := inside h
  exact ⟨z,hz,hw,he⟩

end Exterior

end QINilpotent.PaperI
