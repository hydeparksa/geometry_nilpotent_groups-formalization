module

public import QINilpotent.PaperII.AuditEuler.Grading

/-! Exterior products of a homogeneous basis span the chain space in every positive degree. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit.Positive
open Module MeasureTheory Measure Filter Topology Set Forms Homology Euler Koszul Short.Exterior
open scoped RealInnerProductSpace

variable {L C : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [FiniteDimensional ℝ L] {B : L →ₗ[ℝ] Module.End ℝ L}
    {W : ℕ → Submodule ℝ L} [Group C] [TopologicalSpace C] {A : LinearAction C L}
    {n : ℕ}
    (h : Positive B W A)

noncomputable def piece (n k : ℕ) : Submodule ℝ (Chain L (n+1)) where
  carrier := {x | ∀ r : ℝ, pushChain (h.scale r) _ x = r^(k+1) • x}
  add_mem' := fun {x y} a b r => by rw [map_add,a r,b r,smul_add]
  zero_mem' := fun r => by rw [map_zero,smul_zero]
  smul_mem' := fun t x a r => by rw [map_smul,a r,smul_comm]

theorem pure (v : Fin (n+1) → L) (b : ∀ i, ∃ d : ℕ, v i ∈ W d) :
    ∃ k, simple v ∈ h.piece n k := by
  choose d m using b
  let k := ∑ i, (d i + 1)
  have p : 0 < k := Finset.sum_pos (fun i _ => Nat.succ_pos (d i)) Finset.univ_nonempty
  refine ⟨k-1,fun r => ?_⟩
  have eq : h.scale r ∘ v = fun i => r^(d i + 1) • v i := funext fun i => h.on_layer r (m i)
  rw [push_simple,eq,Nat.sub_add_cancel p]
  apply ContinuousLinearMap.ext
  intro α
  rw [simple_apply,α.map_smul_univ,Finset.prod_pow_eq_pow_sum]
  rfl

theorem chain_total (n : ℕ) : (⨆ k, h.piece n k) = ⊤ := by
  by_contra ht
  obtain ⟨f,nf,kf⟩ := Submodule.exists_le_ker_of_lt_top
    (K := ℝ) (V := Chain L (n+1)) (⨆ k, h.piece n k) (lt_top_iff_ne_top.mpr ht)
  obtain ⟨α,hα⟩ := (Module.evalEquiv ℝ (Form L (n+1))).surjective
    (f.comp LinearMap.toContinuousLinearMap.toLinearMap)
  have he (y : Chain L (n+1)) : f y = y α := (LinearMap.congr_fun hα y.toLinearMap).symm
  have ha : α = 0 := by
    obtain ⟨s,m,t,l⟩ := exists_linearIndependent ℝ (⋃ k, (W k : Set L))
    have top : ⊤ ≤ Submodule.span ℝ (range (Subtype.val : s → L)) := by
      rw [Subtype.range_val,t,Submodule.span_iUnion]
      simp only [Submodule.span_eq,h.total,le_refl]
    let b := Basis.mk l top
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    apply b.ext_alternating
    intro v _
    obtain ⟨k,a⟩ := h.pure (b ∘ v) (fun i => by
      rw [Function.comp_apply,show ⇑b = _ from Basis.coe_mk l top]
      exact Set.mem_iUnion.mp (m (v i).property))
    have z := LinearMap.mem_ker.mp (kf (Submodule.mem_iSup_of_mem k a))
    rw [he,simple_apply] at z
    exact z
  exact nf (LinearMap.ext fun y => by rw [he,ha,map_zero]; rfl)

end QINilpotent.PaperII.Audit.Positive
