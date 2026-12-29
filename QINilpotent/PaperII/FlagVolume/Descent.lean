module

public import QINilpotent.PaperII.Character.Volume

/-! An alternating form killing a subspace in every slot is determined
by its restriction to a complement. In top degree such forms span a
line. In the next degree they vanish. -/
@[expose] public section
namespace QINilpotent.PaperII.FlagVolume
open Module Filter Topology Set Metric Variation Adapted Forms Homology
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {n : ℕ} {S R : Submodule ℝ L} {α β : Form L n}

def Kills (S : Submodule ℝ L) {n : ℕ} (α : Form L n) : Prop :=
  ∀ v j, v j ∈ S → α v = 0

theorem kills_of_left {α : Form L (n+1)} (h : ∀ x ∈ S, ∀ v, α (Matrix.vecCons x v) = 0) :
    Kills S α := by
  intro v j m
  have t := α.map_insertNth j (v j) (j.removeNth v)
  rwa [Fin.insertNth_removeNth,Function.update_eq_self,h _ m,smul_zero] at t

theorem Kills.congr (h : Kills S α) (v w : Fin n → L) (d : ∀ j, v j - w j ∈ S) :
    α v = α w := by
  suffices ∀ s : Finset (Fin n), ∀ v : Fin n → L,
      (∀ j, v j - w j ∈ S) → (∀ j ∉ s, v j = w j) → α v = α w from
    this Finset.univ v d (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => intro v _ e; rw [show v = w from funext fun j => e j (by simp)]
  | @insert i s hi ih =>
    intro v d e
    have t := h (Function.update v i (v i - w i)) i (by rw [Function.update_self]; exact d i)
    rw [α.map_update_sub,Function.update_eq_self,sub_eq_zero] at t
    rw [t]
    apply ih
    · intro j
      by_cases k : j = i
      · simp [k]
      rw [Function.update_of_ne k]
      exact d j
    intro j hj
    by_cases k : j = i
    · simp [k]
    rw [Function.update_of_ne k]
    exact e j (by simp [hj,k])

variable [FiniteDimensional ℝ L]

theorem Kills.descend (h : Kills S α) (d : IsCompl R S) :
    α = (α.compContinuousLinearMap R.subtypeL).compContinuousLinearMap
      (R.projectionOnto S d).toContinuousLinearMap :=
  ContinuousAlternatingMap.ext fun v => h.congr v _ fun j => Submodule.sub_projection_mem d (v j)

theorem Kills.proportional (h : Kills S α) (nz : α ≠ 0) (g : Kills S β)
    (dim : finrank ℝ S + n = finrank ℝ L) : ∃ t : ℝ, β = t • α := by
  obtain ⟨R,d⟩ := S.exists_isCompl
  let u := finBasisOfFinrankEq ℝ R (show finrank ℝ R = n by
    have := Submodule.finrank_add_eq_of_isCompl d
    omega)
  let a := α.compContinuousLinearMap R.subtypeL
  let b := β.compContinuousLinearMap R.subtypeL
  have ne : a u ≠ 0 := by
    intro k
    have eq := top_eq u a
    rw [k,zero_smul] at eq
    apply nz
    rw [h.descend d.symm]
    change a.compContinuousLinearMap _ = 0
    rw [eq]
    rfl
  have eq : b = (b u / a u) • a := by
    calc
      _ = b u • volumeForm u := top_eq _ _
      _ = _ := by
        conv_rhs => rhs; rw [top_eq u a]
        rw [smul_smul,div_mul_cancel₀ _ ne]
  refine ⟨b u / a u,?_⟩
  rw [h.descend d.symm,g.descend d.symm]
  change b.compContinuousLinearMap _ = _
  conv_lhs => lhs; rw [eq]
  rfl

theorem Kills.above {α : Form L (n+1)} (h : Kills S α)
    (dim : finrank ℝ S + n = finrank ℝ L) : α = 0 := by
  obtain ⟨R,d⟩ := S.exists_isCompl
  have t := Submodule.finrank_add_eq_of_isCompl d
  have : Subsingleton (Chain R (n+1)) :=
    (Module.finrank_zero_iff (R:=ℝ)).mp (by
      rw [Euler.chain_finrank,Nat.choose_eq_zero_of_lt (by omega)])
  rw [h.descend d.symm]
  apply ContinuousAlternatingMap.ext
  intro v
  exact DFunLike.congr_fun (Subsingleton.elim (simple ((R.projectionOnto S d.symm) ∘ v)) 0)
    (α.compContinuousLinearMap R.subtypeL)

end QINilpotent.PaperII.FlagVolume
