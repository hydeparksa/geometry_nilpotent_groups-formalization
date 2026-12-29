module

public import QINilpotent.PaperII.Character.Representative

/-! Basic facts about the horizontal frame and composition of the
induced actions on the full algebra and its chains. -/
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

omit [FiniteDimensional ℝ V]

theorem right (h : Plane H x y) : y ≠ 0 := by
  obtain ⟨a,_,s,_,hx,_⟩ := h.swap
  intro t
  exact h.left (a.injective (by rw [hx,t,smul_zero,map_zero]))

theorem frame (h : Plane H x y) : ∃ v : Basis (Fin 2) ℝ V, v 0 = x ∧ v 1 = y := by
  have li : LinearIndependent ℝ ![x,y] := by
    refine linearIndependent_fin2.mpr ⟨right h,?_⟩
    intro r eq
    change r • y = x at eq
    obtain ⟨a,_,hx,hy⟩ := h.scales 2 3 (by norm_num) (by norm_num)
    have t : (2:ℝ) • x = (3:ℝ) • x := by rw [← hx,← eq,map_smul,hy,smul_comm]
    exact (by norm_num : (2:ℝ) ≠ 3) (smul_left_injective ℝ h.left t)
  let S := Submodule.span ℝ (range ![x,y])
  have all : ⊤ ≤ S := by
    intro v _
    obtain ⟨r,s,rfl⟩ := h.span v
    exact S.add_mem (S.smul_mem r (Submodule.subset_span ⟨0,rfl⟩))
      (S.smul_mem s (Submodule.subset_span ⟨1,rfl⟩))
  exact ⟨Basis.mk li all,Basis.mk_apply li all 0,Basis.mk_apply li all 1⟩

theorem product (h : Realises H a A) (k : Realises H u U) :
    Realises H (a*u) (A*U) := by
  obtain ⟨f,⟨hf,r⟩,s⟩ := h
  obtain ⟨g,⟨hg,t⟩,v⟩ := k
  refine ⟨g.trans f,⟨hg.trans hf,?_⟩,?_⟩
  · intro w
    change f (g (H.horizontal.lift w)) = H.horizontal.lift (a (u w))
    rw [t,r]
  · intro z
    change e.exp (A (U z)) = f (g (e.exp z))
    rw [s,v]

omit [FiniteDimensional ℝ L] in
theorem push_mul (A J : L →L[ℝ] L) (z : Chain L n) :
    pushChain A n (pushChain J n z) = pushChain (A*J) n z := rfl

omit [FiniteDimensional ℝ L] in
theorem push_one (z : Chain L n) : pushChain 1 n z = z := rfl

theorem scaled_ne {v : V} (hv : v ≠ 0) (k : a v = s • x) : s ≠ 0 :=
  fun t => hv (a.injective (by rw [k,t,zero_smul,map_zero]))

end QINilpotent.PaperII.Character
