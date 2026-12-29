module

public import QINilpotent.PaperII.SerreQuotient.Surjection

/-! Paper II §13, split:root. The orbit criterion, the uniform bound and the finite-dimensional layers with their equivariant quotient map. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra
open LieAlgebra.SemiDirectSum

variable {K ι L M : Type*} [Field K] [LieRing L] [LieAlgebra K L] [LieRing M] [LieAlgebra K M]
    [DecidableEq ι] {A : Datum ι} {o : ι} {i j : Node o} {u v : Positive K A}
    {s : Chevalley K (A.base o) L} {τ : L →ₗ⁅K⁆ LieDerivation K M M}
attribute [local instance 100] LieRing.ofAssociativeRing
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype ι]

structure RootAction (B : Highest A o s τ) where
  D : L →ₗ⁅K⁆ LieDerivation K (upper K A o) (upper K A o)
  simplePairs : s.Matches (system K A o) (Highest.representation D)
  stable : ∀ n z, ∀ u ∈ stratum K A o n, D z u ∈ stratum K A o n
  π : upper K A o →ₗ⁅K⁆ M
  extra : π ⟨_,top_letter K A o⟩ = B.x
  equivariant : ∀ z x, τ z (π x) = π (D z x)
  onto : Function.Surjective π

variable [CharZero K] [FiniteDimensional K L]

theorem Realisation.quotient (R : Realisation V A o) (h : R.Independent) (b : s.IsBasis)
    (B : Highest A o s τ) : Nonempty (RootAction B) := by
  have p := R.positive_base h
  have g := b.generates p
  obtain ⟨ρ,m⟩ := R.action h s (s.independent p b.regular) g
  obtain ⟨D,k⟩ := derivations s g m
  have e : Highest.representation D = ρ := LieHom.ext k
  rw [← e] at m
  have a := B.relations p b
  obtain ⟨π,t⟩ := B.quotient a
  have extra := B.maps_extra a π t
  have eq := B.equivariant a π t g m
  exact ⟨D,m,fun n => s.invariant _ g m (stable_stratum _ _ _ n),π,extra,eq,
    B.onto g m extra eq⟩

theorem split_root (R : Realisation V A o)
    (r : LinearIndependent ℝ (fun i : Node o => R.beta i.val))
    (b : s.IsBasis) (B : Highest A o s τ) :
    (∀ d, 0 ≤ d → (slice K A d ≠ ⊥ ∧ 0 < R.sq d ↔ RealDegree A d)) ∧
    (∀ d, slice K A d ≠ ⊥ → 0 < R.sq d → finrank K (slice K A d) = 1) ∧
    (∀ d, slice K A d ≠ ⊥ → ‖R.weight d‖ ^ 2 + R.cost * (d o : ℝ)^2 ≤ R.longest) ∧
    (∀ n, FiniteDimensional K (stratum K A o n)) ∧ Nonempty (RootAction B) := by
  have h := R.independent_of_base r
  exact ⟨fun _ => R.criterion K,fun _ => R.multiplicity,fun _ => R.bound,
    R.finite_stratum K h,R.quotient h b B⟩

end QINilpotent.PaperII.Serre
