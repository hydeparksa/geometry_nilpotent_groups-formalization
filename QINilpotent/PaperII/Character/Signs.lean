module

public import QINilpotent.PaperII.Character.Frame

/-! The grading extends diagonal substitutions with arbitrary signs.
Check the lift on the generators against right-nested words. -/
@[expose] public section
namespace QINilpotent.PaperII.Character
open Module Set Parity Bigrading
open scoped ContDiff

open Forms Variation Adapted Homology Retract
variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {n j : ℕ}
    {x y : V} {s t : ℝ} {ι : Type} [Fintype ι] {b : Basis ι ℝ L}
    {w : ι → Parity.Degree} {P : Multiset Parity.Degree}
    {p : Parity.Degree} {z : Chain L (n+1)} {α : Form L (n+1)}
    {τ u : V ≃ₗ[ℝ] V} {J U : L →L[ℝ] L}

theorem scale_pair (h : Plane H x y) (hs : s ≠ 0) (ht : t ≠ 0) :
    ∃ a : V ≃ₗ[ℝ] V, a x = s • x ∧ a y = t • y := by
  obtain ⟨v,hx,hy⟩ := frame h
  let f := v.constr ℝ ![s • x,t • y]
  have k : f x = s • x := (congrArg f hx.symm).trans
    (v.constr_basis ℝ ![s • x,t • y] 0)
  have l : f y = t • y := (congrArg f hy.symm).trans
    (v.constr_basis ℝ ![s • x,t • y] 1)
  have onto : Function.Surjective f := by
    intro z
    obtain ⟨p,q,rfl⟩ := h.span z
    exact ⟨(p/s) • x + (q/t) • y, by
      rw [map_add,map_smul,map_smul,k,l,smul_smul,smul_smul,
        div_mul_cancel₀ _ hs,div_mul_cancel₀ _ ht]⟩
  exact ⟨LinearEquiv.ofBijective f ⟨LinearMap.injective_iff_surjective.mpr onto,onto⟩,k,l⟩

theorem substitute (h : Plane H x y) (s t : ℝ) :
    ∃ T : L →ₗ[ℝ] L, ∀ {r q : ℤ} {z : L}, Word e (i x) (i y) r q z →
      T z = power s t (r,q) • z := by
  obtain ⟨ι,_,b,w,d⟩ := h.grading
  obtain ⟨a,ma,k,l⟩ := h.scales 2 3 (by norm_num) (by norm_num)
  obtain ⟨A,m⟩ := realisation ma
  have act : ∀ j, A.toLinearMap (b j) = code (w j) • b j :=
    diagonal d (bracket m) (by norm_num) (by norm_num) (on_first m k) (on_first m l)
  let T := b.constr ℝ fun j => power s t (w j) • b j
  refine ⟨T,?_⟩
  intro r q z u
  apply (End.mem_eigenspace_iff (f := T) (μ := power s t (r,q))).mp
  refine eigen_le (p := (r,q)) act (fun j e => End.mem_eigenspace_iff.mpr ?_) ⟨?_,?_⟩
  · rw [← e]
    exact b.constr_basis ℝ _ j
  · rw [b.span_eq]
    exact Submodule.mem_top
  exact End.mem_eigenspace_iff.mpr
    (u.eigen (bracket m) (by norm_num) (by norm_num) (on_first m k) (on_first m l))

theorem signs (h : Plane H x y) (hs : s ≠ 0) (ht : t ≠ 0) :
    ∃ a A, Realises H a A ∧ a x = s • x ∧ a y = t • y := by
  obtain ⟨a,hx,hy⟩ := scale_pair h hs ht
  obtain ⟨T,d⟩ := substitute h s t
  refine ⟨a,T.toContinuousLinearMap,Lift.realise H ?_,hx,hy⟩
  constructor
  · intro v
    change T (i v) = i (a v)
    obtain ⟨r,q,rfl⟩ := h.span v
    simp [map_add,map_smul,hx,hy,d .left,d .right,power]
  intro v z
  let S := (T.comp (e.ad (i v)).toLinearMap).eqLocus ((e.ad (i (a v))).toLinearMap.comp T)
  suffices ⊤ ≤ S from this (show z ∈ (⊤ : Submodule ℝ L) from trivial)
  rw [← h.total]
  refine iSup_le fun ⟨r,q⟩ => Submodule.span_le.mpr ?_
  intro u w
  change Word e (i x) (i y) r q u at w
  change T (e.ad (i v) u) = e.ad (i (a v)) (T u)
  obtain ⟨l,m,rfl⟩ := h.span v
  simp only [map_add,map_smul,add_apply,smul_apply,hx,hy,d w,d w.first,d w.second,
    power,zpow_add₀ hs,zpow_add₀ ht,zpow_one,smul_smul,smul_add]
  ring_nf

end QINilpotent.PaperII.Character
