module

public import QINilpotent.PaperI.SmoothWord.Finite

/-! Select a basis of axes and extend its coordinate functionals algebraically. -/
@[expose] public section
namespace QINilpotent.PaperI.Window
open Module Set
open Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff

universe u
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {c : ℕ} (C : CentralFiltration e c)

abbrev Params (n : ℕ) := Fin n → ℝ

noncomputable def unit {n : ℕ} (i : Fin n) : Params n := Pi.single i 1

structure Frame (e : ExpChart G L) (n : ℕ) where
  v : Fin n → ℝ → L
  ax : ∀ i, Axis e (v i)
  project : (ℝ → L) →ₗ[ℝ] Params n
  basis : ∀ i, project (v i) = unit i
  expand : ∀ w, Axis e w → ∀ r, ∑ i, project w i • v i r = w r

include C in
theorem frame [FiniteDimensional ℝ L] : ∃ n, Nonempty (Frame e n) := by
  classical
  obtain ⟨b,hb,hs,li⟩ := exists_linearIndependent ℝ (axes e)
  let A := Submodule.span ℝ (Set.range (Subtype.val : b → ℝ → L))
  have sub : A = Submodule.span ℝ (axes e) := by
    unfold A
    rw [Subtype.range_coe,hs]
  have fd : Module.Finite ℝ A := sub.symm ▸ finite_axes C
  have bi : Finite b := (Basis.span li).linearIndependent.finite
  let := Fintype.ofFinite b
  let a : Basis (Fin (Fintype.card b)) ℝ A := (Basis.span li).reindex (Fintype.equivFin b)
  obtain ⟨p,hp⟩ := a.equivFun.toLinearMap.exists_extend
  have ev (w : A) : p w.val = a.equivFun w := LinearMap.congr_fun hp w
  refine ⟨_,⟨fun i => (a i).val,?_,p,?_,?_⟩⟩
  · intro i
    dsimp only [a]
    rw [Basis.reindex_apply,Basis.span_apply]
    exact hb ((Fintype.equivFin b).symm i).property
  · intro i
    rw [ev]
    ext j
    simp only [unit,Basis.equivFun_self,Pi.single_apply,eq_comm]
  · intro w hw r
    have mem : w ∈ A := sub.symm ▸ Submodule.subset_span (show w ∈ axes e from hw)
    let w' : A := ⟨w,mem⟩
    have eq := congrArg (fun z : A => z.val r) (a.sum_equivFun w')
    rw [show p w = _ from ev w']
    simpa only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,
      Pi.smul_apply] using eq

end QINilpotent.PaperI.Window
