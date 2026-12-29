module

public import QINilpotent.Common.VectorFunctional
public import Mathlib.Topology.Instances.Real.Lemmas

/-! Paper I §§1 and 17. One extension of the ordinary limit works for
all coordinates. There is no boundedness hypothesis on the sequences. -/
@[expose] public section
namespace QINilpotent.PaperI
open Filter Topology Module

def converging : Submodule ℝ (ℕ → ℝ) where
  carrier := {u | ∃ a : ℝ, Tendsto u atTop (𝓝 a)}
  zero_mem' := ⟨0, tendsto_const_nhds⟩
  add_mem' := by
    rintro u v ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a+b, ha.add hb⟩
  smul_mem' := by
    rintro r u ⟨a, ha⟩
    exact ⟨r*a, ha.const_mul r⟩

noncomputable def ordinaryLimit : converging →ₗ[ℝ] ℝ where
  toFun u := Classical.choose u.property
  map_add' u v := tendsto_nhds_unique (Classical.choose_spec (u+v).property)
    ((Classical.choose_spec u.property).add (Classical.choose_spec v.property))
  map_smul' r u := tendsto_nhds_unique (Classical.choose_spec (r • u).property)
    ((Classical.choose_spec u.property).const_mul r)

theorem extend_limit (D : Submodule ℝ (ℕ → ℝ)) (L : D →ₗ[ℝ] ℝ)
    (contains : converging ≤ D)
    (correct : ∀ (u : D) (a : ℝ), Tendsto (u : ℕ → ℝ) atTop (𝓝 a) → L u = a) :
    ∃ F : (ℕ → ℝ) →ₗ[ℝ] ℝ, (∀ u : D, F u = L u) ∧
      ∀ u a, Tendsto u atTop (𝓝 a) → F u = a := by
  obtain ⟨F, h⟩ := L.exists_extend
  have e (u : D) : F u = L u := LinearMap.congr_fun h u
  refine ⟨F, e, ?_⟩
  intro u a ha
  let v : D := ⟨u, contains (show u ∈ converging from ⟨a, ha⟩)⟩
  exact (e v).trans (correct v a ha)

theorem limit_exists :
    ∃ F : (ℕ → ℝ) →ₗ[ℝ] ℝ, ∀ u a, Tendsto u atTop (𝓝 a) → F u = a := by
  obtain ⟨F, _, h⟩ := extend_limit converging ordinaryLimit le_rfl
    (fun u _ hu => tendsto_nhds_unique (Classical.choose_spec u.property) hu)
  exact ⟨F, h⟩

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

noncomputable def vectorLimit (F : (ℕ → ℝ) →ₗ[ℝ] ℝ) (u : ℕ → V) : V :=
  vectorFunctional F u

theorem vectorLimit_eval (F : (ℕ → ℝ) →ₗ[ℝ] ℝ) (u : ℕ → V) (f : V →ₗ[ℝ] ℝ) :
    f (vectorLimit F u) = F (fun j => f (u j)) := vectorFunctional_eval F u f

theorem limit_map (F : (ℕ → ℝ) →ₗ[ℝ] ℝ) (u : ℕ → V) (d : V →ₗ[ℝ] W) :
    d (vectorLimit F u) = vectorLimit F (fun j => d (u j)) := vectorFunctional_map F u d

theorem limit_equation (F : (ℕ → ℝ) →ₗ[ℝ] ℝ)
    (correct : ∀ u a, Tendsto u atTop (𝓝 a) → F u = a)
    (u : ℕ → V) (d : V →ₗ[ℝ] W) (w : W)
    (h : ∀ f : W →ₗ[ℝ] ℝ, Tendsto (fun j => f (d (u j))) atTop (𝓝 (f w))) :
    d (vectorLimit F u) = w := by
  rw [limit_map]
  apply (evalEquiv ℝ W).injective
  apply LinearMap.ext
  intro f
  change f (vectorLimit F _) = f w
  rw [vectorLimit_eval]
  exact correct _ _ (h f)

/-- Simultaneous solution of the correction equation and the prescribed
second block. Here q is the desired sequence after subtracting π₂ A.
Only the errors have to converge. -/
theorem simultaneous_limit {M : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] (D : Submodule ℝ (ℕ → ℝ)) (L : D →ₗ[ℝ] ℝ)
    (contains : converging ≤ D)
    (correct : ∀ (u : D) (a : ℝ), Tendsto (u : ℕ → ℝ) atTop (𝓝 a) → L u = a)
    (u : ℕ → V) (d : V →ₗ[ℝ] W) (w : W) (π : V →ₗ[ℝ] M) (q : ℕ → M)
    (domain : ∀ f : M →ₗ[ℝ] ℝ, (fun j => f (q j)) ∈ D)
    (eqn : ∀ f : W →ₗ[ℝ] ℝ, Tendsto (fun j => f (d (u j))) atTop (𝓝 (f w)))
    (err : ∀ f : M →ₗ[ℝ] ℝ, Tendsto (fun j => f (π (u j)) - f (q j)) atTop (𝓝 0)) :
    ∃ K : V, d K = w ∧ ∀ f : M →ₗ[ℝ] ℝ, f (π K) = L ⟨_, domain f⟩ := by
  obtain ⟨F, agrees, lim⟩ := extend_limit D L contains correct
  refine ⟨vectorLimit F u, limit_equation F lim u d w eqn, ?_⟩
  intro f
  rw [limit_map, vectorLimit_eval, ← agrees]
  have h := lim ((fun j => f (π (u j))) - (fun j => f (q j))) 0 (err f)
  rw [map_sub, sub_eq_zero] at h
  exact h

end QINilpotent.PaperI
