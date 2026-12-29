module

public import QINilpotent.PaperI.TransportForms.Action
public import QINilpotent.PaperI.TransportMotion.Speed

/-! The infinitesimal action on a pair of arguments. Only the nilpotence of each separate endomorphism is needed. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

open scoped TensorProduct
open Detection

variable {U : Type*} [AddCommGroup U] [Module ℝ U]
    {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    (C : CentralFiltration e c)
    {r : L → Module.End ℝ U} {T : Triple U ℝ} {M : L →ₗ[ℝ] U}
    {A : Submodule ℝ U} {D : Submodule ℝ L}
    (stable : Stable r A) (ideal : e.ideal D)

theorem restricted_nil {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A : Submodule ℝ V} {f : Module.End ℝ V} (h : ∀ a ∈ A, f a ∈ A)
    (n : IsNilpotent f) : IsNilpotent (f.restrict h) := by
  obtain ⟨k,hk⟩ := n
  have a (v : A) (j : ℕ) : ((f.restrict h ^ j) v : V) = (f ^ j) v := by
    induction j with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ j ih =>
      rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,LinearMap.restrict_apply]
      exact congrArg f ih
  refine ⟨k,LinearMap.ext fun v => Subtype.ext ?_⟩
  rw [a,hk]
  rfl

include C in
theorem adjoint_nil (X : L) : IsNilpotent (e.ad X).toLinearMap := by
  refine ⟨c,LinearMap.ext fun Y => ?_⟩
  have h (n : ℕ) : ((e.ad X).toLinearMap ^ n) Y ∈ C.stage n := by
    induction n with
    | zero => rw [C.start]; exact Submodule.mem_top
    | succ n ih => rw [pow_succ']; exact C.lower X ih
  have ht := h c
  rw [C.stop,Submodule.mem_bot] at ht
  exact ht

theorem pair_nil {V : Type*} [AddCommGroup V] [Module ℝ V]
    {f : Module.End ℝ U} {g : Module.End ℝ V} (hf : IsNilpotent f) (hg : IsNilpotent g) :
    IsNilpotent (TensorProduct.map f (1 : Module.End ℝ V) +
      TensorProduct.map (1 : Module.End ℝ U) g) := by
  apply Commute.isNilpotent_add
  · rw [Commute,SemiconjBy,← TensorProduct.map_mul,← TensorProduct.map_mul,
      one_mul,one_mul,mul_one,mul_one]
  · obtain ⟨n,h⟩ := hf
    exact ⟨n,by rw [TensorProduct.map_pow,h]; simp⟩
  obtain ⟨n,h⟩ := hg
  exact ⟨n,by rw [TensorProduct.map_pow,h]; simp⟩

noncomputable def act (X : L) : Module.End ℝ (A ⊗[ℝ] D) :=
  TensorProduct.map ((r X).restrict (stable X)) 1 +
    TensorProduct.map 1 ((e.ad X).toLinearMap.restrict (fun _ hx => ideal X hx))

theorem act_pure (X : L) (i : A) (Y : D) :
    act stable ideal X (i ⊗ₜ[ℝ] Y) =
      (⟨r X i, stable X _ i.property⟩ : A) ⊗ₜ[ℝ] Y +
      i ⊗ₜ[ℝ] (⟨e.ad X Y, ideal X Y.property⟩ : D) := by
  rw [act,LinearMap.add_apply,TensorProduct.map_tmul,TensorProduct.map_tmul]
  rfl

include C in
theorem act_nil (h : Compatible T r) (X : L) : IsNilpotent (act stable ideal X) :=
  pair_nil (restricted_nil _ (h.single X)) (restricted_nil _ (adjoint_nil C X))

end QINilpotent.PaperI.Transport
