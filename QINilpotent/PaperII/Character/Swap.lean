module

public import QINilpotent.PaperII.Character.Signs

/-! Normalise an exchange of the two axes to an involution. Its
action on chains interchanges the two exponents. -/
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

structure Swap (H : Stratified e D i c) (x y : V) (τ : V ≃ₗ[ℝ] V)
    (J : L →L[ℝ] L) : Prop where
  realises : Realises H τ J
  left : τ x = y
  right : τ y = x
  square : J*J = 1

theorem swap_exists (h : Plane H x y) : ∃ τ J, Swap H x y τ J := by
  obtain ⟨a,m,s,t,hx,hy⟩ := h.swap
  obtain ⟨A,u⟩ := realisation m
  have hs := scaled_ne h.left hx
  have ht := scaled_ne (right h) hy
  obtain ⟨b,B,d,k,l⟩ := signs h (inv_ne_zero hs) (inv_ne_zero ht)
  have f : (a*b) x = y := by change a (b x) = y; rw [k,map_smul,hx,inv_smul_smul₀ hs]
  have g : (a*b) y = x := by change a (b y) = x; rw [l,map_smul,hy,inv_smul_smul₀ ht]
  have j := product u d
  refine ⟨_,_,j,f,g,?_⟩
  have sq : (a*b)*(a*b) = 1 := by
    ext v
    obtain ⟨r,s,rfl⟩ := h.span v
    change (a*b) ((a*b) _) = _
    simp [map_add,map_smul,f,g]
  have two := product j j
  rw [sq] at two
  exact (extend_eq two).symm.trans (extend_eq (Homology.identity H))

omit [FiniteDimensional ℝ V]

theorem Swap.inv (r : Swap H x y τ J) (z : Chain L n) :
    pushChain J n (pushChain J n z) = z := by rw [push_mul,r.square,push_one]

theorem Eigen.swap (h : Eigen H x y p z) (r : Swap H x y τ J) :
    Eigen H x y p.swap (pushChain J (n+1) z) := by
  intro a A m s t hs ht hx hy
  have k : (τ*(a*τ)) x = t • x := by
    change τ (a (τ x)) = _
    rw [r.left,hy,map_smul,r.right]
  have l : (τ*(a*τ)) y = s • y := by
    change τ (a (τ y)) = _
    rw [r.right,hx,map_smul,r.left]
  have d := h (product r.realises (product m r.realises)) ht hs k l
  have q : power t s p = power s t p.swap := mul_comm _ _
  rw [q,← push_mul,← push_mul] at d
  rw [← r.inv (pushChain A _ _),d,map_smul]

theorem Eigen.swapped (h : Eigen H x y p z) (r : Swap H x y τ J)
    (m : Realises H a A) (hs : s ≠ 0) (ht : t ≠ 0) (hx : a x = s • y) (hy : a y = t • x) :
    pushChain A _ z = power s t p • pushChain J _ z := by
  have k : (τ*a) x = s • x := by change τ (a x) = _; rw [hx,map_smul,r.right]
  have l : (τ*a) y = t • y := by change τ (a y) = _; rw [hy,map_smul,r.left]
  have d := h (product r.realises m) hs ht k l
  rw [← push_mul] at d
  rw [← r.inv (pushChain A _ _),d,map_smul]

end QINilpotent.PaperII.Character
