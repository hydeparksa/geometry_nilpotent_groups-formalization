module

public import QINilpotent.PaperII.RealLayers.Graph

/-! An infinitesimal intertwining identity on the first layer propagates through the simultaneous graph. In particular both its image and its kernel are stable. -/
@[expose] public section
namespace QINilpotent.PaperII.RealLayers
open Module Set LieAlgebra
open OrthogonalModel PeriodicModel

variable {L M : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing M] [LieAlgebra ℝ M]
    {D : Pair ℝ L} {P : Submodule ℝ L} {θ : D.P →ₗ[ℝ] M}
    {x y a b : L} {u v : M} {n m : ℕ}

def Compatible (θ : D.P →ₗ[ℝ] M) :=
  ∀ a, ∀ h : a ∈ D.k, ∃ F : LieDerivation ℝ M M,
    ∀ x : D.P, θ ⟨⁅a,x.val⁆,D.kp h x.property⟩ = F (θ x)

theorem propagate (h : a ∈ D.k) (F : LieDerivation ℝ M M)
    (e : ∀ x : D.P, θ ⟨⁅a,x.val⁆,D.kp h x.property⟩ = F (θ x))
    (p : (x,u) ∈ joint θ n) : (⁅a,x⁆,F u) ∈ joint θ n := by
  let T := (ad ℝ L a).prodMap F.toLinearMap
  have t : ∀ z ∈ (D.P.subtype.prod θ).range, T z ∈ (D.P.subtype.prod θ).range := by
    rintro _ ⟨v,rfl⟩
    exact ⟨⟨⁅a,v.val⁆,D.kp h v.property⟩,Prod.ext rfl (e v)⟩
  have g : ∀ v w, T ⁅v,w⁆ = ⁅T v,w⁆ + ⁅v,T w⁆ := by
    rintro ⟨x,u⟩ ⟨y,v⟩
    exact Prod.ext (leibniz_lie a x y) ((F.apply_lie_eq_add u v).trans (add_comm _ _))
  exact stable_words T t n g (x,u) p

theorem domain_stable (h : Compatible θ) (m : a ∈ D.k) (k : x ∈ words D.P n) :
    ⁅a,x⁆ ∈ words D.P n := by
  rw [← first_image θ] at k ⊢
  obtain ⟨⟨z,u⟩,p,b⟩ := k
  change z = x at b
  subst x
  obtain ⟨F,e⟩ := h a m
  exact ⟨_,propagate m F e p,rfl⟩

noncomputable def nulls (θ : D.P →ₗ[ℝ] M) (n : ℕ) :=
  (joint θ n).comap (LinearMap.inl ℝ L M)

theorem nulls_stable (h : Compatible θ) (m : a ∈ D.k) (k : x ∈ nulls θ n) :
    ⁅a,x⁆ ∈ nulls θ n := by
  obtain ⟨F,e⟩ := h a m
  have p := propagate m F e (show (x,(0:M)) ∈ joint θ n from k)
  rw [map_zero] at p
  exact p

end QINilpotent.PaperII.RealLayers
