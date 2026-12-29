module

public import QINilpotent.PaperII.Loss.Slice

/-! Finite coordinates on the slice. Cutting the sum at
height h retains precisely the parameters of strictly smaller height. -/
@[expose] public section
namespace QINilpotent.PaperII.Loss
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
    {W : Type*} [AddCommGroup W] [Module ℝ W] {j l z : W} {π : (T →ₗ[ℝ] ℝ) →ₗ[ℝ] W}
variable {d : System G T W}

abbrev System.Parameters (d : System G T W) := (j : d.indices) → d.part j.val

noncomputable def System.portion (d : System G T W) (s : Finset d.indices) :
    d.Parameters →ₗ[ℝ] (V →L[ℝ] V) :=
  ∑ j ∈ s, (d.part j.val).subtype.comp (LinearMap.proj j)

noncomputable def System.total (d : System G T W) := d.portion Finset.univ

noncomputable def System.below (d : System G T W) (r : ℝ) :=
  d.portion (Finset.univ.filter (fun j => d.height j.val < r))

theorem System.portion_apply (d : System G T W) (s : Finset d.indices) (v : d.Parameters) :
    d.portion s v = ∑ j ∈ s, (v j).val := by
  rw [portion,LinearMap.sum_apply]
  rfl

theorem System.portion_mem (d : System G T W) (s : Finset d.indices) (v : d.Parameters) :
    d.portion s v ∈ d.slice := by
  rw [d.portion_apply]
  exact Submodule.sum_mem _ (fun j _ => d.include_part j.property (v j).property)

theorem System.range (d : System G T W) : LinearMap.range d.total = d.slice := by
  classical
  refine le_antisymm (LinearMap.range_le_iff_comap.mpr ?_) (iSup_le fun j X m => ?_)
  · exact top_unique (fun v _ => d.portion_mem Finset.univ v)
  let v : d.Parameters := Pi.single j (⟨X,m⟩ : d.part j.val)
  refine ⟨v,?_⟩
  rw [total,portion_apply,Finset.sum_eq_single j]
  · simp [v]
  · intro l _ n
    simp [v,n]
  simp

theorem System.represent (d : System G T W)
    (a : F ∈ orbit G (d.row 0)) (h : Transverse (d.row 0) F) :
    ∃ v : d.Parameters, push (exp (d.total v)) (d.row 0) = F := by
  obtain ⟨X,m,e⟩ := d.valid.global d.torus d.closed d.polar d.exposed a h
  rw [← d.range] at m
  obtain ⟨v,rfl⟩ := m
  exact ⟨v,e.symm⟩

end QINilpotent.PaperII.Loss
