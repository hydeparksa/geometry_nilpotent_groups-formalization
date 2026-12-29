module

public import QINilpotent.PaperII.FlagVolume.Projection

/-! Omitting one horizontal direction from the volume and
extending by zero across the complement. -/
@[expose] public section
namespace QINilpotent.PaperII.FlagVolume
open Module Filter Topology Set Metric Variation Adapted Forms Homology
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {K P Q : Submodule ℝ L} {x y z : L} {α : Form L n} {q : ℕ}
    {v : V} {u : Basis (Fin (n+1)) ℝ P} {d : Fin (n+1) → ℕ}

noncomputable def omitForm (h : IsCompl P Q) (u : Basis (Fin (n+1)) ℝ P) (Y : P) :
    Form L n := (interior u Y).compContinuousLinearMap (proj h)

theorem kills (h : IsCompl P Q) (u : Basis (Fin (n+1)) ℝ P) (Y : P) :
    Kills (Q ⊔ ℝ ∙ (Y : L)) (omitForm h u Y) := by
  cases n with
  | zero => intro _ j; exact j.elim0
  | succ n =>
    apply kills_of_left
    intro x hx v
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hz
    let w := proj h ∘ v
    have eq : proj h ∘ Matrix.vecCons (y + t • (Y : L)) v = Matrix.vecCons (t • Y) w := by
      funext a
      cases a using Fin.cases with
      | zero => simp [proj_zero h hy,proj_left]
      | succ => rfl
    unfold omitForm
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,eq]
    change (interior u Y).curryLeft (t • Y) w = 0
    rw [map_smul,smul_apply]
    have dup : (interior u Y).curryLeft Y w = 0 :=
      (volumeForm u).map_eq_zero_of_eq (Matrix.vecCons Y (Matrix.vecCons Y w))
        (i := 0) (j := 1) rfl (by simp)
    rw [dup,smul_zero]

theorem codim (h : IsCompl P Q) (u : Basis (Fin (n+1)) ℝ P) (hx : x ∈ P) (nx : x ≠ 0) :
    finrank ℝ ↥(Q ⊔ ℝ ∙ x) + n = finrank ℝ L := by
  have t := Submodule.finrank_sup_add_finrank_inf_eq Q (ℝ ∙ x)
  have he : Disjoint Q (ℝ ∙ x) :=
    Submodule.disjoint_span_singleton.mpr (fun hq => Submodule.disjoint_def.mp h.disjoint x hx hq)
  rw [he.eq_bot,Submodule.finrank_eq_zero.mpr rfl,finrank_span_singleton nx] at t
  have p := Submodule.finrank_add_eq_of_isCompl h
  rw [finrank_eq_card_basis u,Fintype.card_fin] at p
  omega

omit [FiniteDimensional ℝ L] in
theorem graded_line (g : Graded H Q) (v : V) : Graded H (Q ⊔ ℝ ∙ i v) := by
  intro j x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  refine Submodule.add_mem_sup (g j y hy) ?_
  have hz' : z ∈ stratum e i 0 := by
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [stratum]
    exact ⟨t • v,map_smul _ _ _⟩
  by_cases k : 0 = j
  · rw [← k,H.layer_eq hz']
    exact hz
  rw [H.layer_zero k hz']
  exact Submodule.zero_mem _

end QINilpotent.PaperII.FlagVolume
