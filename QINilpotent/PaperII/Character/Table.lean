module

public import QINilpotent.PaperII.Character.Pairing

/-! Read coefficients on the two monomial components. Taking the same
linear combination of a cycle and its swap as of a cocycle and its
pullback packages the two diagonal and two transition coefficients in
one test. -/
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
open Cartan
variable {P₁ : (L →L[ℝ] L) → ℝ} {η : ℝ}

structure Table (H : Stratified e D i c) (x y : V) (P : (L →L[ℝ] L) → ℝ)
    (f g : ℝ → ℝ → ℝ) : Prop where
  test : HomologyTest e D P
  diag : ∀ ⦃a A⦄, Realises H a A → ∀ ⦃s t : ℝ⦄, s ≠ 0 → t ≠ 0 →
    a x = s • x → a y = t • y → P A = f s t
  anti : ∀ ⦃a A⦄, Realises H a A → ∀ ⦃s t : ℝ⦄, s ≠ 0 → t ≠ 0 →
    a x = s • y → a y = t • x → P A = g s t

noncomputable def pairPower (p : Parity.Degree) (s t : ℝ) := power s t p + power s t p.swap

omit [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ L] in
theorem minor_eval (z : Chain L n) (α : Form L n) (A : L →L[ℝ] L) :
    minor z α A = pushChain A _ z α := rfl

theorem single (h : Representative H x y p j z) (r : Swap H x y τ J) :
    ∃ (η : ℝ) (P : (L →L[ℝ] L) → ℝ), (η = 1 ∨ η = -1) ∧
      Table H x y P (fun s t => power s t p) (fun s t => η * power s t p) := by
  obtain ⟨η,k,α,m,d,f⟩ := h.sign r
  refine ⟨η,_,k,HomologyTest.coeff h.cycle.1 m.1 h.cycle.2 m.2,?_,?_⟩
  · intro a A u s t hs ht hx hy
    rw [minor_eval,h.eigen u hs ht hx hy,smul_apply,d,smul_eq_mul,mul_one]
  intro a A u s t hs ht hx hy
  rw [minor_eval,h.eigen.swapped r u hs ht hx hy,smul_apply,f,smul_eq_mul,mul_comm]

theorem paired (h : Representative H x y p j z) (u : Plane H x y)
    (r : Swap H x y τ J) (ne : p ≠ p.swap) (he : η = 1 ∨ η = -1) :
    ∃ P, Table H x y P (pairPower p) (fun s t => η * pairPower p s t) := by
  obtain ⟨α,m,k,l⟩ := h.distinct u r ne
  let w := pushChain J (n+1) z
  let β := α + η • α.compContinuousLinearMap J
  have b : β ∈ cocycles H (n+1) j :=
    Submodule.add_mem _ m (Submodule.smul_mem _ η (pull r.realises m))
  have c : z + η • w ∈ cycles e D n j := Submodule.add_mem _ h.cycle
    (Submodule.smul_mem _ η (push_cycle r.realises h.cycle))
  have f : z β = 1 := by
    unfold β
    rw [map_add,map_smul,← Homology.push_apply,k,l,smul_zero,add_zero]
  have g : pushChain J (n+1) z β = η := by
    unfold β
    rw [map_add,map_smul,← Homology.push_apply,r.inv,l,k,smul_eq_mul,mul_one,zero_add]
  refine ⟨_,HomologyTest.coeff c.1 b.1 c.2 b.2,?_,?_⟩
  · intro a A v s t hs ht hx hy
    unfold w
    rw [minor_eval,map_add (pushChain A _),map_smul (pushChain A _),h.eigen v hs ht hx hy,
      (h.eigen.swap r) v hs ht hx hy,add_apply,smul_apply,smul_apply,smul_apply,f,g]
    rcases he with rfl|rfl <;> simp [pairPower,smul_eq_mul]
  intro a A v s t hs ht hx hy
  unfold w
  rw [minor_eval,map_add (pushChain A _),map_smul (pushChain A _),h.eigen.swapped r v hs ht hx hy,
    (h.eigen.swap r).swapped r v hs ht hx hy,r.inv,add_apply,smul_apply,smul_apply,smul_apply,f,g]
  simp only [pairPower, smul_eq_mul]
  ring

end QINilpotent.PaperII.Character
