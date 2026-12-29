module

public import QINilpotent.PaperII.PeriodicModel.Crossing

/-! For either parity an invariant pairing with the generating part is the restriction of a symmetric invariant form on the matrix model. -/
@[expose] public section
namespace QINilpotent.PaperII.PeriodicModel
open Module Set LieAlgebra
open Serre

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {x y z a b : L} {n m : ℤ}
namespace Pair
variable (D : Pair K L) {Q : Submodule K L} {C : LinearMap.BilinForm K L}
variable {F : End K L}

structure Extension (Q : Submodule K L) (C : LinearMap.BilinForm K L) where
  B : LinearMap.BilinForm K L
  symm : ∀ x y, B x y = B y x
  inv : ∀ x ∈ D.k ⊔ D.P, ∀ y ∈ D.k ⊔ D.P, ∀ z ∈ D.k ⊔ D.P, B ⁅x,y⁆ z = B x ⁅y,z⁆
  agrees : ∀ x ∈ D.P, ∀ y ∈ Q, B x y = C x y

theorem Crossing.invariant {D : Pair K L} (t : D.Crossing F)
    (h : x ∈ D.k ⊔ D.P) (k : y ∈ D.k ⊔ D.P) (m : z ∈ D.k ⊔ D.P) :
    D.mixed F ⁅x,y⁆ z = D.mixed F x ⁅y,z⁆ := by
  obtain ⟨x,hx,a,ha,rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨y,hy,b,hb,rfl⟩ := Submodule.mem_sup.mp k
  obtain ⟨z,hz,c,hc,rfl⟩ := Submodule.mem_sup.mp m
  simp only [add_lie,lie_add,map_add,LinearMap.add_apply]
  rw [t.inv (.inl hx) (.inl hy) (.inl hz),t.inv (.inl hx) (.inl hy) (.inr hc),
    t.inv (.inl hx) (.inr hb) (.inl hz),t.inv (.inl hx) (.inr hb) (.inr hc),
    t.inv (.inr ha) (.inl hy) (.inl hz),t.inv (.inr ha) (.inl hy) (.inr hc),
    t.inv (.inr ha) (.inr hb) (.inl hz),t.inv (.inr ha) (.inr hb) (.inr hc)]

variable [FiniteDimensional K L]

theorem extend_mixed (h : D.Invariant D.k C) : Nonempty (D.Extension D.k C) := by
  let G := D.dual D.regularK C
  let F := G.comp (D.dual D.regularP D.T)
  have e : ∀ x ∈ D.P, F x = G x := fun x p => by simp [F,D.dual_eq p]
  have t : D.Crossing F := by
    refine ⟨?_,fun _ _ => D.dual_mem _ _ _,?_⟩
    · intro a x k p
      rw [e _ (D.kp k p),e x p]
      exact D.dual_commute h k p
    · intro x k
      simp [F,D.dual_zero k]
  refine ⟨D.mixed F,D.mixed_symm F,fun _ a _ b _ c => t.invariant a b c,?_⟩
  intro x p y q
  rw [t.pk p q,e x p]
  exact D.dual_apply _ _ _ q

theorem extend_same (s : D.Scalar) (h : D.Invariant D.P C) : Nonempty (D.Extension D.P C) := by
  obtain ⟨r,t⟩ := s (D.dual D.regularP C) (fun _ _ a b => D.dual_commute h a b)
    (fun _ _ => D.dual_mem _ _ _)
  refine ⟨r • D.T,?_,?_,?_⟩
  · intro x y
    change r • D.T x y = r • D.T y x
    rw [D.symm]
  · intro x _ y _ z _
    change r • D.T ⁅x,y⁆ z = r • D.T x ⁅y,z⁆
    rw [D.inv]
  · intro x p y q
    rw [← D.dual_apply D.regularP C x q,t _ p,map_smul]
    rfl

theorem extend (s : D.Scalar) (h : D.Invariant (D.part n) C) :
    Nonempty (D.Extension (D.part n) C) := by
  unfold part at h ⊢
  split at h
  · rw [ite_eq_left (by assumption)]; exact D.extend_mixed h
  rw [ite_eq_right (by assumption)]; exact D.extend_same s h

end Pair

end QINilpotent.PaperII.PeriodicModel
