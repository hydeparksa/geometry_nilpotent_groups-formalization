module

public import QINilpotent.PaperI.TransportCost.Covariance
public import QINilpotent.PaperI.RowCosts.Forward

/-! Differentiating algebraic finite-dimensional parameters without choosing a norm. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

variable {U V E : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : ℝ} {x : ℝ → U} {dx : U} {y : ℝ → V} {dy : V}

def Speed (x : ℝ → U) (v : U) (t : ℝ) : Prop :=
  ∀ l : Dual ℝ U, HasDerivAt (fun s => l (x s)) (l v) t

namespace Speed

theorem arrow (h : Speed x dx t) (f : U →ₗ[ℝ] V) :
    Speed (fun s => f (x s)) (f dx) t := fun l => h (l.comp f)

theorem subspace (h : Speed x dx t) {A : Submodule ℝ U} (a : ∀ s, x s ∈ A)
    (b : dx ∈ A) : Speed (fun s => (⟨x s,a s⟩ : A)) ⟨dx,b⟩ t := by
  intro l
  obtain ⟨g,rfl⟩ := l.exists_extend
  exact h g

theorem belongs (h : Speed x dx t) {A : Submodule ℝ U} (a : ∀ s, x s ∈ A) :
    dx ∈ A := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff A dx).mp
  intro l hl
  have c := h l
  simp only [show ∀ s, l (x s) = 0 from fun s => (A.mem_dualAnnihilator _).mp hl _ (a s)] at c
  exact c.unique (hasDerivAt_const _ _)

theorem lift [FiniteDimensional ℝ U] (h : Speed x dx t) (f : U →ₗ[ℝ] E) :
    HasDerivAt (fun s => f (x s)) (f dx) t := by
  have k := Parallel.differentiate (T := fun _ => f) (d := 0)
    (fun _ => hasDerivAt_const _ _) h
  simpa only [LinearMap.zero_apply,zero_add] using k

theorem bilinear [FiniteDimensional ℝ U] [FiniteDimensional ℝ V]
    (h : Speed x dx t) (k : Speed y dy t) (f : U →ₗ[ℝ] V →ₗ[ℝ] E) :
    HasDerivAt (fun s => f (x s) (y s)) (f dx (y t) + f (x t) dy) t :=
  Parallel.differentiate (T := fun s => f (x s)) (d := f dx) (fun v => h.lift (f.flip v)) k

theorem pair [FiniteDimensional ℝ U] [FiniteDimensional ℝ V]
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    (h : Speed x dx t) (k : Speed y dy t) (f : U →ₗ[ℝ] V →ₗ[ℝ] W) :
    Speed (fun s => f (x s) (y s)) (f dx (y t) + f (x t) dy) t := by
  intro l
  rw [map_add]
  exact h.bilinear k (f.compr₂ l)

theorem test [FiniteDimensional ℝ E] {z : ℝ → E} {dz : E} (h : HasDerivAt z dz t) :
    Speed z dz t := fun l => l.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ h

end Speed

end QINilpotent.PaperI.Transport
