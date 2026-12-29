module

public import QINilpotent.PaperII.DoubleWall.Coordinates
public import QINilpotent.PaperII.DoubleWall.Trace

/-! Paper II §12. Successively splitting off Clifford lines gives
the divisibility of the short multiplicity by one plus the long
multiplicity. With a fourth unit only one line remains. -/
@[expose] public section
namespace QINilpotent.PaperII.DoubleWall
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open Edge

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}
variable {C W : V →L[ℝ] V}

variable (d : Pair G D α)
include d

theorem Pair.full : Stable G α (rootSpace G T (-α)) :=
  ⟨le_rfl,fun z v => d.short_mem z v⟩

theorem Pair.divides_stable (m : Stable G α M) :
    1 + multiplicity G (α+α) ∣ finrank ℝ M := by
  generalize e : finrank ℝ M = n
  induction n using Nat.strong_induction_on generalizing M with
  | ind n ih =>
    by_cases h : M = ⊥
    · rw [← e,Submodule.finrank_eq_zero.mpr h]
      exact dvd_zero _
    obtain ⟨X,x,nx⟩ := M.ne_bot_iff.mp h
    have u := Strings.normalise d.ne (m.le x) nx
    have a := coordinates_dimension d m u (M.smul_mem _ x)
    rw [e] at a
    have l : finrank ℝ ((LinearMap.ker (coordinates d m u)).map M.subtype) < n := by omega
    have t := ih _ l (stable_kernel d m u) rfl
    rw [← a]
    exact dvd_add (dvd_refl _) t

theorem Pair.divides : 1 + multiplicity G (α+α) ∣ multiplicity G α :=
  d.divides_stable d.full

theorem Pair.dimension : 1 + multiplicity G (α+α) ≤ multiplicity G α :=
  Nat.le_of_dvd (lt_of_lt_of_le (by decide : 0 < 2) d.many) d.divides

theorem Pair.seven (t : Triple G α X A B C) (f : Fourth G α A B C W) :
    multiplicity G (α+α) = 7 ∧ multiplicity G α = 8 := by
  have e := t.eight d f
  have h : LinearMap.ker (coordinates d d.full t.u) = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro Y k
    exact Subtype.ext (t.no_outside d f Y.property
      ((coordinates_zero d d.full t.u Y.property).mp k))
  have a := coordinates_dimension d d.full t.u t.u.1
  rw [Submodule.finrank_map_subtype_eq,Submodule.finrank_eq_zero.mpr h,add_zero] at a
  change 1 + multiplicity G (α+α) = multiplicity G α at a
  exact ⟨by omega,e⟩

end QINilpotent.PaperII.DoubleWall
