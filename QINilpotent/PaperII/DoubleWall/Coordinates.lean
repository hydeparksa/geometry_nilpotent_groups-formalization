module

public import QINilpotent.PaperII.DoubleWall.Line

/-! Paper II §12. Coordinates along a Clifford line in an
invariant subspace. The kernel is again invariant. -/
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

structure Stable (G : Subgroup (V ≃ₗ[ℝ] V)) (α : T →ₗ[ℝ] ℝ)
    (M : Submodule ℝ (V →L[ℝ] V)) : Prop where
  le : M ≤ rootSpace G T (-α)
  closed : ∀ {Z Y}, Z ∈ rootSpace G T (-(α+α)) → Y ∈ M → cliff Z Y ∈ M

variable (d : Pair G D α) (m : Stable G α M) (u : UnitLowering G α X)

noncomputable def coordinates : M →ₗ[ℝ] ℝ × (rootSpace G T (-(α+α))) :=
  ((dot α X).domRestrict M).prod
    (((cross X).domRestrict M).codRestrict _ fun Y => d.long_mem u.1 (m.le Y.property))

include d m u

theorem coordinates_zero (v : Y ∈ M) :
    coordinates d m u ⟨Y,v⟩ = 0 ↔ Apart α X Y := by
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h,congrArg (fun z => z.2.val) h⟩
  · exact fun h => Prod.ext h.orth (Subtype.ext h.vanish)

theorem coordinates_onto (x : X ∈ M) : Function.Surjective (coordinates d m u) := by
  rintro ⟨r,z⟩
  refine ⟨⟨r • X + cliff z.val X,M.add_mem (M.smul_mem r x) (m.closed z.property x)⟩,
    Prod.ext ?_ (Subtype.ext ?_)⟩
  · change dot α X (r • X + cliff z.val X) = r
    rw [map_add,map_smul,smul_eq_mul,u.2,mul_one,dot_symm _ X,perpendicular,add_zero]
  · change cross X (r • X + cliff z.val X) = z.val
    rw [map_add,map_smul,cross_self,smul_zero,zero_add,d.splitting u z.property]

theorem stable_kernel : Stable G α ((LinearMap.ker (coordinates d m u)).map M.subtype) := by
  refine ⟨le_trans (M.map_subtype_le _) m.le,?_⟩
  rintro Z Y z ⟨⟨Y,v⟩,k,rfl⟩
  have h := (coordinates_zero d m u v).mp k
  refine ⟨⟨_,m.closed z v⟩,(coordinates_zero d m u _).mpr ?_,rfl⟩
  by_cases n : Z = 0
  · rw [n,map_zero,LinearMap.zero_apply]
    exact ⟨map_zero _,map_zero _⟩
  have p := dot_pos (ne_of_positive d.long) n
  have l := d.line_right u (m.le v) h (Strings.normalise (ne_of_positive d.long) z n)
  have e : (Real.sqrt (dot (α+α) Z Z))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr p).ne'
  constructor
  · have t := l.orth
    rw [map_smul cliff,LinearMap.smul_apply,map_smul] at t
    exact (smul_eq_zero.mp t).resolve_left e
  · have t := l.vanish
    rw [map_smul cliff,LinearMap.smul_apply,map_smul] at t
    exact (smul_eq_zero.mp t).resolve_left e

theorem coordinates_dimension (x : X ∈ M) :
    1 + multiplicity G (α+α) + finrank ℝ ((LinearMap.ker (coordinates d m u)).map M.subtype) =
      finrank ℝ M := by
  have t := (coordinates d m u).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (coordinates_onto d m u x),finrank_top,finrank_prod,
    finrank_self] at t
  rw [Submodule.finrank_map_subtype_eq]
  exact t

end QINilpotent.PaperII.DoubleWall
