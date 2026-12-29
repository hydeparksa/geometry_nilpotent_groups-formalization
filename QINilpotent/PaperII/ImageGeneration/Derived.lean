module

public import QINilpotent.PaperII.ImageGeneration.Roots

/-! The possible orthogonal remainder centralises all lowerings and thus acts by a scalar. -/
@[expose] public section
namespace QINilpotent.PaperII.Images
open Module Set
open Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule
open SymbolLoss

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S J I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {r : ℝ}
variable {R : Submodule ℝ (V →L[ℝ] V)} (h : Summit M Y μ x) (c : BracketClosed R)
    (down : ∀ α ∈ nodes M Y, rootSpace M T (-α) ≤ R)
    (up : ∀ α ∈ nodes M Y, ∀ X ∈ rootSpace M T (-α), X† ∈ R)

include h in
theorem scalar_operator (a : X ∈ rootSpace M T 0)
    (comm : ∀ α ∈ nodes M Y, ∀ A ∈ rootSpace M T (-α), br A X = 0) :
    ∃ t : ℝ, X = t • 1 := by
  have m := root_shift a h.top
  rw [add_zero] at m
  obtain ⟨t,eq⟩ := h.scalar m
  let P := (X.toLinearMap - t • (LinearMap.id : End ℝ V)).ker
  have test (u : V) : u ∈ P ↔ X u = t • u := sub_eq_zero
  have g : cyclic M (hSpace T μ) ≤ P := by
    refine simple_suffices h.toChamber h.highest ?_ ?_
    · intro v hv
      obtain ⟨s,rfl⟩ := h.scalar hv
      rw [test,map_smul,eq,smul_comm]
    intro α b A k v hv
    have e := apply_br (comm _ b A k) v
    change A (X v) = X (A v) + 0 at e
    rw [add_zero,(test v).mp hv,map_smul] at e
    exact (test _).mpr e.symm
  rw [h.spans] at g
  exact ⟨t,ContinuousLinearMap.ext fun v => (test v).mp (g trivial)⟩

include h c down up in
theorem residual_zero (a : X ∈ derived (alg M)) (o : ∀ A ∈ R, frob X A = 0) : X = 0 := by
  have d := closed_alg h.closed
  have stable := stable_alg h.closed h.polar
  have m := residual_neutral h c down up (d.ideal.le a) o
  have comm (α) (b : α ∈ nodes M Y) (A) (k : A ∈ rootSpace M T (-α)) : br A X = 0 := by
    have w := root_bracket h.closed k m
    rw [add_zero] at w
    apply frob_zero
    rw [frob_br]
    exact o _ (c (up α b A k) (down α b w))
  obtain ⟨t,e⟩ := scalar_operator h m comm
  apply Submodule.disjoint_def.mp (centre_disjoint stable) X _ a
  refine (mem_centre d stable).mpr ⟨d.ideal.le a,fun A _ => ?_⟩
  rw [e,map_smul,LinearMap.smul_apply]
  change t • ((1 : V →L[ℝ] V)*A - A*1) = 0
  rw [one_mul,mul_one,sub_self,smul_zero]

include h c down up in
theorem derived_generated : derived (alg M) ≤ R := by
  let P := derived (alg M) ⊓ R
  have b : BracketClosed P := fun _ _ z w => ⟨(closed_alg h.closed).ideal.closed z.1 w.1,c z.2 w.2⟩
  have dn (α) (a : α ∈ nodes M Y) : rootSpace M T (-α) ≤ P :=
    fun _ m => ⟨root_derived h.torus.le m (neg_ne_zero.mpr (ne_of_positive a.1)),down α a m⟩
  have rp (α) (a : α ∈ nodes M Y) (X) (m : X ∈ rootSpace M T (-α)) : X† ∈ P :=
    ⟨(stable_alg h.closed h.polar).derived_stable (dn α a m).1,up α a X m⟩
  intro X hx
  obtain ⟨A,t,o⟩ := frob_projection P X
  rw [sub_eq_zero.mp (residual_zero h b dn rp ((derived (alg M)).sub_mem hx t.1) o)]
  exact t.2

end QINilpotent.PaperII.Images
