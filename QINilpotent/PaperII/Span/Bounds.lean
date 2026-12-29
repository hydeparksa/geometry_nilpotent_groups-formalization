module

public import QINilpotent.PaperII.Span.Activity

/-! Bounds on the weights of one summand. In a dominant
direction strict positivity on just the active roots suffices to
separate the generating space from all its descendants. -/
@[expose] public section
namespace QINilpotent.PaperII.Span
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Retract
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {E F W : Submodule ℝ V} {H Z : T} {S R : Set (T →ₗ[ℝ] ℝ)} {r s : ℝ}

theorem lower_le (h : ∀ α ∈ positive G D, rootSpace G T (-α) ≤ preserving F) :
    lowering G D ≤ preserving F := by
  apply iSup_le
  rintro ⟨β,d⟩ X m
  by_cases n : X = 0
  · rw [n]; exact Submodule.zero_mem _
  have q : 0 < (-β) D := by rwa [LinearMap.neg_apply,← map_neg]
  have u : X ∈ rootSpace G T (-(-β)) := by rwa [neg_neg]
  exact h _ ⟨q,mem_adjointWeights.mpr ⟨_,u,n⟩⟩ u

theorem Chamber.active_nonempty (c : Chamber G D) (u : Highest G D μ)
    (hi : Adapted.Irreducible G) (d : derived (alg G) ⊓ symmetric V ≠ ⊥) :
    (active G D μ).Nonempty := by
  by_contra z
  apply d
  apply no_symmetric_derived c.torus c.closed c.polar c.regular
  apply raising_trivial c.torus c.closed c.polar c.regular hi u
  refine le_antisymm (lower_suffices c.torus c.closed c.regular u le_rfl (lower_le ?_))
    (le_cyclic _ _)
  intro α h X k x m
  rw [c.kill u h (fun a => z ⟨α,a⟩) k m]
  exact Submodule.zero_mem _

theorem Chamber.bound (c : Chamber G D) (u : Highest G D μ)
    (a : μ ∈ S) (step : ∀ ν ∈ S, ∀ α ∈ positive G D, ν ≠ μ ∨ α ∈ active G D μ → ν + -α ∈ S) :
    cyclic G (hSpace T μ) ≤ faceSpace S := by
  refine lower_suffices c.torus c.closed c.regular u (in_face a) (lower_le ?_)
  intro α h X k x m
  refine face_induction (motive := fun z => X z ∈ faceSpace S) m ?_
    (by rw [map_zero]; exact Submodule.zero_mem _) ?_
  · intro ν b y n
    by_cases q : ν ≠ μ ∨ α ∈ active G D μ
    · exact in_face (step ν b _ h q) (root_shift k n)
    push Not at q
    rw [q.1] at n
    rw [c.kill u h q.2 k n]
    exact Submodule.zero_mem _
  · intro y z p q
    rw [map_add]
    exact Submodule.add_mem _ p q

theorem Chamber.upper (c : Chamber G D) (u : Highest G D μ) (k : Dominant G D H) :
    cyclic G (hSpace T μ) ≤ faceSpace {ν : T →ₗ[ℝ] ℝ | ν H ≤ μ H} := by
  refine c.bound u (by simp) ?_
  intro ν h α a _
  simp only [mem_ofPred_eq,LinearMap.add_apply,LinearMap.neg_apply] at h ⊢
  linarith [k _ a]

theorem Chamber.strict (c : Chamber G D) (u : Highest G D μ) (k : Dominant G D H)
    (p : ∀ α ∈ active G D μ, 0 < α H) :
    cyclic G (hSpace T μ) ≤ faceSpace {ν : T →ₗ[ℝ] ℝ | ν = μ ∨ ν H < μ H} := by
  refine c.bound u (Or.inl rfl) ?_
  intro ν h α a z
  right
  rcases h with rfl|e
  · rw [LinearMap.add_apply,LinearMap.neg_apply]
    exact add_lt_of_neg_right _ (neg_lt_zero.mpr (p _ (z.resolve_left (not_not.mpr rfl))))
  rw [LinearMap.add_apply,LinearMap.neg_apply]
  linarith [k _ a]

end QINilpotent.PaperII.Span
