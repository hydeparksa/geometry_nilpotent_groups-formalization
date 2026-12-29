module

public import QINilpotent.PaperI.CommonLimit
public import QINilpotent.PaperI.Generation

/-! Paper I §17, from the two limits following eq:cuteq to the isomorphism.
The analytic construction of the corrected sequence is a separate obligation. -/
@[expose] public section
namespace QINilpotent.PaperI
open Filter Topology Module
variable {H G : Type*} [LieRing H] [LieAlgebra ℝ H] [LieRing G] [LieAlgebra ℝ G]

def correctionAt (A : G →ₗ[ℝ] H) (J : Submodule ℝ H) (x y : G) :
    (G →ₗ[ℝ] J) →ₗ[ℝ] H where
  toFun k := ⁅A x, (k y : H)⁆ + ⁅(k x : H), A y⁆ - (k ⁅x,y⁆ : H)
  map_add' := by
    intro k l
    simp only [LinearMap.add_apply, Submodule.coe_add, lie_add, add_lie]
    abel
  map_smul' := by
    intro r k
    simp only [LinearMap.smul_apply, Submodule.coe_smul_of_tower, lie_smul, smul_lie,
      smul_add, smul_sub, RingHom.id_apply]

theorem markedLift_of_limits [LieModule.IsNilpotent H H]
    [FiniteDimensional ℝ G] [FiniteDimensional ℝ H]
    {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
    (dims : finrank ℝ G = finrank ℝ H) (A : G →ₗ[ℝ] H)
    (first : ∀ y : H, ∃ x : G, y - A x ∈ layer H 1)
    (J : Submodule ℝ H) (derived : J ≤ (layer H 1).toSubmodule)
    (commute : ∀ a b : J, ⁅(a : H), (b : H)⁆ = 0)
    (D : Submodule ℝ (ℕ → ℝ)) (L : D →ₗ[ℝ] ℝ)
    (contains : converging ≤ D)
    (correct : ∀ (u : D) (a : ℝ), Tendsto (u : ℕ → ℝ) atTop (𝓝 a) → L u = a)
    (π : H →ₗ[ℝ] M) (q : ℕ → G →ₗ[ℝ] M)
    (domain : ∀ x (f : M →ₗ[ℝ] ℝ), (fun j => f (q j x)) ∈ D)
    (u : ℕ → G →ₗ[ℝ] J)
    (eqn : ∀ x y (f : H →ₗ[ℝ] ℝ),
      Tendsto (fun j => f (correctionAt A J x y (u j))) atTop
        (𝓝 (f (A ⁅x,y⁆ - ⁅A x, A y⁆))))
    (mark : ∀ x (f : M →ₗ[ℝ] ℝ),
      Tendsto (fun j => f (π (A x + u j x)) - f (q j x)) atTop (𝓝 0)) :
    ∃ B : G ≃ₗ⁅ℝ⁆ H, (∀ x, B x - A x ∈ J) ∧
      ∀ x (f : M →ₗ[ℝ] ℝ), f (π (B x)) = L ⟨_, domain x f⟩ := by
  obtain ⟨F, agrees, lim⟩ := extend_limit D L contains correct
  let k := vectorLimit F u
  let b := A + J.subtype.comp k
  have bracket (x y : G) : b ⁅x,y⁆ = ⁅b x, b y⁆ := by
    have e := limit_equation F lim u (correctionAt A J x y) _ (eqn x y)
    change ⁅A x, (k y : H)⁆ + ⁅(k x : H), A y⁆ - (k ⁅x,y⁆ : H) =
      A ⁅x,y⁆ - ⁅A x, A y⁆ at e
    change A ⁅x,y⁆ + (k ⁅x,y⁆ : H) = ⁅A x + (k x : H), A y + (k y : H)⁆
    rw [add_lie, lie_add, lie_add, commute, add_zero]
    rw [sub_eq_iff_eq_add.mp e.symm]
    abel
  let B : G →ₗ⁅ℝ⁆ H := { b with map_lie' := fun {x y} => bracket x y }
  have bij : Function.Bijective B := by
    apply marked_bijective B dims
    intro y
    obtain ⟨x, hx⟩ := first y
    refine ⟨x, ?_⟩
    change y - (A x + (k x : H)) ∈ layer H 1
    rw [← sub_sub]
    exact (layer H 1).sub_mem hx (derived (k x).property)
  refine ⟨LieEquiv.ofBijective B bij, ?_, ?_⟩
  · intro x
    change A x + (k x : H) - A x ∈ J
    rw [add_sub_cancel_left]
    exact (k x).property
  · intro x f
    let l : (G →ₗ[ℝ] J) →ₗ[ℝ] ℝ :=
      f.comp (π.comp (J.subtype.comp (LinearMap.applyₗ (R := ℝ) (M₂ := J) x)))
    change f (π (A x + (k x : H))) = _
    rw [map_add, map_add, ← agrees]
    change f (π (A x)) + l (vectorLimit F u) = F (fun j => f (q j x))
    rw [vectorLimit_eval]
    have h := lim (((fun _ => f (π (A x))) + (fun j => l (u j))) -
      (fun j => f (q j x))) 0 (by
        have h := mark x f
        simp only [map_add] at h
        exact h)
    rw [map_sub, map_add, lim _ _ tendsto_const_nhds, sub_eq_zero] at h
    exact h

end QINilpotent.PaperI
