module

public import QINilpotent.PaperII.Orbit.Highest

/-! Subspaces preserved by operators, their infinitesimal generators and
their flows. Images are taken in the original horizontal space. -/
@[expose] public section
namespace QINilpotent.PaperII.Orbit
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {E F W : Submodule ℝ V}

noncomputable def push (A : V →L[ℝ] V) (E : Submodule ℝ V) := E.map A.toLinearMap

def preserving (E : Submodule ℝ V) : Submodule ℝ (V →L[ℝ] V) where
  carrier := {A | ∀ x ∈ E, A x ∈ E}
  zero_mem' := fun _ _ => E.zero_mem
  add_mem' := fun a b x h => E.add_mem (a x h) (b x h)
  smul_mem' := fun r _ a x h => E.smul_mem r (a x h)

omit [FiniteDimensional ℝ V] in
theorem push_mul (A B : V →L[ℝ] V) (E : Submodule ℝ V) : push (A*B) E = push A (push B E) :=
  Submodule.map_comp B.toLinearMap A.toLinearMap E

omit [FiniteDimensional ℝ V] in
theorem push_one (E : Submodule ℝ V) : push 1 E = E := E.map_id

omit [FiniteDimensional ℝ V] in
theorem push_le : push A E ≤ F ↔ ∀ x ∈ E, A x ∈ F :=
  ⟨fun h x y => h ⟨x,y,rfl⟩,by rintro h _ ⟨x,y,rfl⟩; exact h x y⟩

omit [FiniteDimensional ℝ V] in
theorem preserves_mul (h : A ∈ preserving E) (k : B ∈ preserving E) : A*B ∈ preserving E :=
  fun x m => h _ (k x m)

theorem push_finrank (a : A ∈ operators G) (E : Submodule ℝ V) :
    finrank ℝ (push A E) = finrank ℝ E := by
  obtain ⟨a,_,rfl⟩ := a
  exact a.finrank_map_eq E

theorem push_eq (a : A ∈ operators G) (h : A ∈ preserving E) : push A E = E :=
  Submodule.eq_of_le_of_finrank_le (push_le.mpr h) (push_finrank a E).ge

theorem preserves_flow (h : X ∈ preserving E) (s : ℝ) : flow X s ∈ preserving E :=
  (one_mul (flow X s)) ▸ right_flow_mem (show (1 : V →L[ℝ] V) ∈ preserving E from fun _ x => x)
    (fun _ b => preserves_mul b h) s

theorem push_flow (h : X ∈ preserving E) (s : ℝ) : push (flow X s) E = E := by
  apply le_antisymm (push_le.mpr (preserves_flow h s))
  intro x a
  exact ⟨_,preserves_flow h (-s) _ a,flow_inverse X s x⟩

theorem preserves_exp (h : X ∈ preserving E) : NormedSpace.exp X ∈ preserving E := by
  simpa only [flow,one_smul] using preserves_flow h 1

theorem preserves_principal (hg : ClosedGroup G) (e : alg G ≤ preserving E) (a : A ∈ principal G) :
    A ∈ preserving E :=
  hg.generate (P := fun B => B ∈ preserving E) (fun _ x => x)
    (fun _ _ b _ x s => preserves_mul b (preserves_flow (e x) s)) a

theorem preserves_neutral (a : X ∈ rootSpace G T 0) : X ∈ preserving (hSpace T μ) := by
  intro x h
  simpa only [add_zero] using root_shift a h

theorem Highest.fixed (h : Highest G D μ) (a : X ∈ raising G D) (b : x ∈ hSpace T μ) (s : ℝ) :
    flow X s x = x := by
  have e : X x = (0 : ℝ) • x := by rw [h.kills a b,zero_smul]
  rw [flow_eigen e,mul_zero,Real.exp_zero,one_smul]

end QINilpotent.PaperII.Orbit
