module

public import QINilpotent.PaperII.FaceOrbit.Bound

/-! The chamber group fixes the highest weight and permutes
the nodes, including when a group element reverses the highest line. -/
@[expose] public section
namespace QINilpotent.PaperII.FaceOrbit
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}

theorem fixes (g : Generated G D μ) (k : A ∈ operators (Mstar G D)) :
    (mem_Mstar.mp k).1.twist μ = μ := by
  let h := (mem_Mstar.mp k).1
  obtain ⟨v,m,n⟩ := mem_weights.mp g.highest.occurs
  have e : hSpace T (h.twist μ) = hSpace T μ :=
    Loss.unique_top g ⟨_,k,h.space _⟩
  exact weight_unique (show v ∈ hSpace T (h.twist μ) from e.symm ▸ m) m n

theorem node (c : Chamber G D) (k : A ∈ operators (Mstar G D)) (a : α ∈ nodes G D) :
    (mem_Mstar.mp k).1.twist α ∈ nodes G D := by
  let h := (mem_Mstar.mp k).1
  refine ⟨c.positive_shift k a.1,fun β b γ f e =>
    a.2 _ (c.positive_shift (adj_Mstar k) b) _ (c.positive_shift (adj_Mstar k) f) ?_⟩
  change h.adjoint.twist (β+γ) = α
  rw [e,h.cancel_twist]

theorem nodes_image (c : Chamber G D) (k : A ∈ operators (Mstar G D)) (j : J ⊆ nodes G D) :
    (mem_Mstar.mp k).1.twist '' J ⊆ nodes G D := by
  rintro _ ⟨α,a,rfl⟩
  exact node c k (j a)

theorem losses (h : Normalises G T A) (a : ξ ∈ AddSubmonoid.closure J) :
    h.twist ξ ∈ AddSubmonoid.closure (h.twist '' J) := by
  induction a using AddSubmonoid.closure_induction with
  | mem β b => exact AddSubmonoid.subset_closure ⟨_,b,rfl⟩
  | zero => exact zero_mem _
  | add _ _ _ _ b c => exact add_mem b c

theorem carry (g : Generated G D μ) (k : A ∈ operators (Mstar G D)) (m : x ∈ piece μ J) :
    A x ∈ piece μ ((mem_Mstar.mp k).1.twist '' J) := by
  let h := (mem_Mstar.mp k).1
  refine face_induction (motive := fun v => A v ∈ piece μ (h.twist '' J)) m ?_
    (by rw [map_zero]; exact Submodule.zero_mem _) ?_
  · intro ν a v n
    apply in_piece _ (h.horizontal n)
    exact (show h.twist μ = μ from fixes g k) ▸
      (show h.twist μ - h.twist ν ∈ _ from losses h a.2)
  intro v w a b
  rw [map_add]
  exact Submodule.add_mem _ a b

theorem translate (g : Generated G D μ) (k : A ∈ operators (Mstar G D)) (J : Set (T →ₗ[ℝ] ℝ)) :
    push A (piece μ J) = piece μ ((mem_Mstar.mp k).1.twist '' J) := by
  let h := (mem_Mstar.mp k).1
  apply le_antisymm
  · rintro _ ⟨x,m,rfl⟩
    exact carry g k m
  intro y m
  have b := carry g (adj_Mstar k) m
  change (A†) y ∈ piece μ (h.adjoint.twist '' (h.twist '' J)) at b
  rw [Set.image_image,show (fun z => h.adjoint.twist (h.twist z)) = id from
    funext h.cancel_twist,Set.image_id] at b
  refine ⟨_,b,?_⟩
  change (A * A†) y = y
  rw [K_mul_adj h.orthogonal]
  rfl

end QINilpotent.PaperII.FaceOrbit
