module

public import QINilpotent.PaperI.ConePowers.Hessian

/-! Vanishing pure powers on a block follow once the commutator readings determine the diagonal readings. -/
@[expose] public section
namespace QINilpotent.PaperI.Cones
open Module Set
open PaperII PaperII.FiniteType

variable {M ι κ V Z : Type*} [AddCommGroup M] [Module ℂ M]
    [Module ℝ M] [IsScalarTower ℝ ℂ M]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    {F : Components V Z M} {X : V → End ℂ M} {t : Triple V Z} {d : ℕ}

def PurePower (F : Components V Z M) (X : V → End ℂ M) (v : V) :=
  ∀ p : Dual ℝ Z, Power (X v) (F.z p)

theorem block_powers [Finite ι] (sys : F.solves t X) (c : central X d) (v : ι → V)
    (h : ∀ l, (∀ i j, t.T (sample F l) (v i) (v j) = 0) →
      ∀ i, t.T (v i) (v i) (sample F l) = 0) :
    ∀ i, PurePower F X (v i) := by
  let b := Module.finBasis ℝ (Dual ℝ Z)
  obtain ⟨m,k⟩ := (read_squares sys v b h).kills (c.reindex v)
  exact fun i p => ⟨m,(killed.apply b F.z k p).power i⟩

omit [FiniteDimensional ℝ Z] [IsScalarTower ℝ ℂ M] in
theorem square_power (sys : F.solves t X) (x : V)
    (h : ∀ l, t.T x x (sample F l) = 0) : PurePower F X x := by
  intro p
  refine ⟨2,?_⟩
  rw [sq,mul_apply_eq_comp,hessian sys]
  by_contra n
  obtain ⟨l,q,_⟩ := Submodule.exists_le_ker_of_notMem
    (show F.u (p.comp (t.T x x)) ∉ (⊥ : Submodule ℝ M) from n)
  apply q
  rw [← sample_apply,LinearMap.comp_apply,h,map_zero]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z] [IsScalarTower ℝ ℂ M] in
theorem projected_power (sys : F.solves t X) (c : central X d) {x : V}
    (h : PurePower F X x) (y z : V) (p : Dual ℝ Z) :
    Power (X x) (F.u (p.comp (t.T z y))) := by
  rw [← hessian sys]
  exact ((h p).stable c x z).stable c x y

end QINilpotent.PaperI.Cones
