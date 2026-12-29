module

public import QINilpotent.PaperII.FirstRow.Obstruction

/-! A nonzero invariant space contains a joint weight vector of
maximal value in the chosen direction. Use the same simultaneous
diagonalisation as for the whole algebra. -/
@[expose] public section
namespace QINilpotent.PaperII.FirstRow
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open Loss FaceOrbit

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}
    {W : Type*} [AddCommGroup W] [Module ℝ W] {j l z : W} {π : (T →ₗ[ℝ] ℝ) →ₗ[ℝ] W}
variable {d : System G T W} {u : d.indices}

theorem maximal (t : Torus G T) (D : T) (l : M ≤ alg G) (n : M ≠ ⊥)
    (s : ∀ H : T, ∀ X ∈ M, br H.val X ∈ M) :
    ∃ α, ∃ X ∈ M, X ∈ rootSpace G T α ∧ X ≠ 0 ∧
      ∀ β, ∀ Y ∈ M, Y ∈ rootSpace G T β → Y ≠ 0 → β D ≤ α D := by
  let ρ : T →ₗ[ℝ] M →ₗ[ℝ] M := LinearMap.mk₂ ℝ
    (fun H X => ⟨br H.val X.val,s H _ X.property⟩)
    (fun H K X => Subtype.ext (by
      change br (H.val + K.val) X.val = _
      rw [map_add,LinearMap.add_apply]; rfl))
    (fun r H X => Subtype.ext (by
      change br (r • H.val) X.val = _
      rw [map_smul,LinearMap.smul_apply]; rfl))
    (fun H X Y => Subtype.ext (map_add (br H.val) X.val Y.val))
    (fun r H X => Subtype.ext (map_smul (br H.val) r X.val))
  have a : iSupIndep (weight ρ) ∧ (⨆ μ, weight ρ μ) = ⊤ := by
    apply joint (frobCore M)
    · intro H X Y
      change frob (br H.val X.val) Y.val = frob X.val (br H.val Y.val)
      rw [frob_br,t.sym H.property]
    intro H K
    apply LinearMap.ext
    intro X
    apply Subtype.ext
    change br H.val (br K.val X.val) = br K.val (br H.val X.val)
    rw [br_jacobi,t.comm H.property K.property,map_zero,LinearMap.zero_apply,zero_add]
  have b : (Roots.weights ρ).Nonempty := by
    obtain ⟨X,m,z⟩ := M.ne_bot_iff.mp n
    by_contra h
    have e : (⊤ : Submodule ℝ M) ≤ ⊥ :=
      a.2 ▸ (iSup_le (fun α => (of_not_not fun v => h ⟨α,v⟩ : weight ρ α = ⊥).le))
    have ez : (⟨X,m⟩ : M) = 0 := e (show (⟨X,m⟩ : M) ∈ ⊤ from trivial)
    exact z (congrArg Subtype.val ez)
  obtain ⟨α,w,r⟩ := (weight_finite a.1).exists_maximalFor (fun ν => ν D) _ b
  obtain ⟨X,k,u⟩ := mem_weights.mp w
  refine ⟨α,X.val,X.property,⟨l X.property,fun H => congrArg Subtype.val
    (mem_weight.mp k H)⟩,fun e => u (Subtype.ext e),?_⟩
  intro β Y m q p
  apply le_of_not_gt
  intro v
  exact v.not_ge (r (mem_weights.mpr ⟨⟨Y,m⟩,
    mem_weight.mpr fun H => Subtype.ext (q.2 H),fun e => p (congrArg Subtype.val e)⟩) v.le)

end QINilpotent.PaperII.FirstRow
