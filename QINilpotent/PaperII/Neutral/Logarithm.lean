module

public import QINilpotent.PaperII.Neutral.Eigenspace

/-! Recovering the real infinitesimal weights from the time-one operator. -/
@[expose] public section
namespace QINilpotent.PaperII.Neutral
open Module Forms Homology Cut Set
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {m n s : ℕ} {x y : L} {M N P : Submodule ℝ L}
    {C : Chain L n} {u : Fin n → L} {p : Fin s → L}
    {G V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    {A : L →L[ℝ] L} {r t : ℝ} {w : Fin s → ℝ} {W : Submodule ℝ L}

def IsLog (A : L →L[ℝ] L) (M : Submodule ℝ L) (X : End ℝ L) : Prop :=
  ∀ ⦃r : ℝ⦄ ⦃x : L⦄, x ∈ M → x ∈ eig A r → X x = r • x

omit [FiniteDimensional ℝ L] in
theorem eigen_basis_entry {b : Basis (Fin s) ℝ M} (h : ∀ j, (b j : L) ∈ eig A (w j))
    (y : M) (he : (y : L) ∈ eig A t) (j : Fin s) (hij : (b.repr y) j ≠ 0) : w j = t := by
  let R := b.constr ℝ fun j => Real.exp (w j) • b j
  have eq : M.subtype.comp R = A.toLinearMap.comp M.subtype := by
    refine b.ext fun k => ?_
    rw [LinearMap.comp_apply,LinearMap.comp_apply,Basis.constr_basis,map_smul]
    exact (mem_eig.mp (h k)).symm
  have hR : R y = Real.exp t • y := Subtype.ext
    ((LinearMap.congr_fun eq y).trans (mem_eig.mp he))
  have ev : (b.coord j).comp R = Real.exp (w j) • b.coord j := by
    refine b.ext fun k => ?_
    rw [LinearMap.comp_apply,Basis.constr_basis,map_smul,LinearMap.smul_apply]
    by_cases hj : k = j
    · rw [hj]
    · simp [hj]
  have e := LinearMap.congr_fun ev y
  rw [LinearMap.comp_apply,hR,map_smul,LinearMap.smul_apply] at e
  exact Real.exp_injective (mul_right_cancel₀ hij e.symm)

theorem Diagonal.logarithm (d : Diagonal e i A M) : ∃ X : End ℝ L, IsLog A M X := by
  have span : Submodule.span ℝ (directions e i A M univ) = M := by
    exact le_antisymm (Submodule.span_le.mpr (fun _ hx => hx.1)) d
  obtain ⟨b,hb⟩ := basis_in span
  choose w _ hw using fun j => (hb j).2.2
  obtain ⟨f,hf⟩ := M.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr M.subtype_injective)
  let R := b.constr ℝ fun j => w j • b j
  refine ⟨M.subtype.comp (R.comp f),?_⟩
  intro t x hx he
  let y : M := ⟨x,hx⟩
  have hy : R y = t • y := by
    rw [← b.sum_repr y,map_sum,Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul,Basis.constr_basis,smul_comm (b.repr y j)]
    by_cases hz : b.repr y j = 0
    · rw [hz,zero_smul,smul_zero,smul_zero]
    · rw [eigen_basis_entry hw y he j hz]
  have k : f x = y := LinearMap.congr_fun hf y
  rw [LinearMap.comp_apply,LinearMap.comp_apply,k,hy,map_smul]
  rfl

end QINilpotent.PaperII.Neutral
