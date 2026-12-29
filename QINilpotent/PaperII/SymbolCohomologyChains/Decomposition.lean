module

public import QINilpotent.PaperII.SymbolCohomologyChains.Cap

/-! The Carnot projections commute with the boundary. Horizontal contraction shifts degree by one. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex.Cohom
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct ComplexConjugate RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {n j k q : ℕ}
    {α : Dual ℂ (Vec L)} {ρ : Dual ℂ (Vec V)} {x y : Vec L} {u : Vec V}
    {B : Vec (Chain L (n+1))} {C : Vec (Chain L (n+2))} {Z : Vec (Chain L n)}

omit [FiniteDimensional ℝ V]

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem empty_degree (e : ExpChart G L) (D : Dilations G) (v : Fin 0 → L) :
    inc (simple v) ∈ degree e D 0 0 := by
  rw [degree,mem_inc]
  change chainWeight e D 0 (simple v)
  intro r hr b
  rw [pow_zero,one_smul]
  exact DFunLike.congr_fun (congrArg Forms.simple
    (show D.linear e r ∘ v = v from funext fun j => j.elim0)) b

theorem point_degree (H : Stratified e D i c) (a : x ∈ layer e i j) :
    point x ∈ degree e D 1 (j+1) := by
  rw [point_eq]
  have t := degree_ins H a (empty_degree e D ![])
  rw [add_zero] at t
  exact t

omit [FiniteDimensional ℝ L] in
theorem layer_span (H : Stratified e D i c) : (⨆ k, layer e i k) = ⊤ := by
  let S := ⨆ k, layer e i k
  apply top_unique
  intro x hx
  clear hx
  induction x using vec_induction with
  | add v w p q => exact S.add_mem p q
  | mul t v p => exact S.smul_mem t p
  | real v =>
    induction v using H.layer_induction with
    | zero => rw [map_zero]; exact S.zero_mem
    | add x y a b => rw [map_add]; exact S.add_mem a b
    | mem j x h => exact (le_iSup (layer e i) j) (mem_inc.mpr h)

theorem degree_span (H : Stratified e D i c) (n : ℕ) : (⨆ q, degree e D n q) = ⊤ := by
  induction n with
  | zero => exact chains_top (fun v => (le_iSup (degree e D 0) 0) (empty_degree e D v))
  | succ n ih =>
    apply ins_top
    intro x C
    have d : x ∈ ⨆ k, layer e i k := by rw [layer_span H];trivial
    induction d using Submodule.iSup_induction' _ with
    | zero => rw [map_zero,LinearMap.zero_apply];exact Submodule.zero_mem _
    | add u v _ _ p q => rw [map_add,LinearMap.add_apply];exact Submodule.add_mem _ p q
    | mem k x h =>
      have t : C ∈ ⨆ q, degree e D n q := by rw [ih];trivial
      induction t using Submodule.iSup_induction' _ with
      | zero => rw [map_zero];exact Submodule.zero_mem _
      | add u v _ _ p q => rw [map_add];exact Submodule.add_mem _ p q
      | mem j C v => exact (le_iSup (degree e D (n+1)) (k+1+j)) (degree_ins H h v)

theorem cut_mem (H : Stratified e D i c) (q : ℕ) (Z : Vec (Chain L n)) :
    base (cut H n q) Z ∈ degree e D n q :=
  mem_map (P := ⊤) (fun _ _ => cut_degree H q _) (by rw [Submodule.baseChange_top];trivial)

theorem cut_bd (H : Stratified e D i c) (q : ℕ) (B : Vec (Chain L (n+1))) :
    base (cut H n q) (bd H n B) = bd H n (base (cut H _ q) B) := by
  have t : B ∈ ⨆ j, degree e D (n+1) j := by rw [degree_span H]; trivial
  induction t using Submodule.iSup_induction' _ with
  | zero => rw [map_zero,map_zero,map_zero,map_zero]
  | add u v _ _ p q => rw [map_add,map_add,p,q,map_add,map_add]
  | mem j C v =>
    by_cases z : j = q
    · subst j
      rw [(degree_cut H).mp v,(degree_cut H).mp (degree_bd H v)]
    rw [cut_offC H v z,cut_offC H (degree_bd H v) z,map_zero]

theorem cut_cap (H : Stratified e D i c) (ρ : Dual ℂ (Vec V)) (q : ℕ) (B : Vec (Chain L (n+1))) :
    base (cut H n q) (capMap H ρ n B) = capMap H ρ n (base (cut H _ (q+1)) B) := by
  have t : B ∈ ⨆ j, degree e D (n+1) j := by rw [degree_span H]; trivial
  induction t using Submodule.iSup_induction' _ with
  | zero => rw [map_zero,map_zero,map_zero,map_zero]
  | add u v _ _ p q => rw [map_add,map_add,p,q,map_add,map_add]
  | mem j C v =>
    by_cases z : capMap H ρ n C = 0
    · by_cases s : j = q+1
      · subst j;rw [(degree_cut H).mp v,z,map_zero]
      rw [cut_offC H v s,z,map_zero,map_zero]
    obtain ⟨k,s,u⟩ := degree_con H v (coord_cov H ρ) z
    by_cases a : k = q
    · subst k
      rw [show j=q+1 by omega] at v
      rw [(degree_cut H).mp v]
      exact (degree_cut H).mp u
    rw [cut_offC H v (show j≠q+1 by omega),map_zero]
    exact cut_offC H u a

end SymbolComplex.Cohom

end QINilpotent.PaperII
