module

public import QINilpotent.PaperII.ShortAtoms.Sum

/-! A finite difference is a finite linear combination of finite atomic measures. Vanishing on all monomials implies vanishing for arbitrary functions of the same readings. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Area Crossing
variable {G ι : Type*} {a : ι → G → ℂ} {p : ι → Prop}
    {f g : G → ℂ} {W : Set G} {x y : G}
variable {L : Type*} [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {D : Dilations G} {F : G → G} {b : G → ℂ}
variable {γ : ℂ → G} {u z : ℂ} {n : ℕ}

def FiniteString (F : G → G) (γ : ℂ → G) (u z : ℂ) (n : ℕ) :=
  ∀ k : ℕ, k ≤ n → (preimages F univ (γ (z + k • u))).Finite

def MomentsOn (e : ExpChart G L) (D : Dilations G) (F : G → G) (b : G → ℂ)
    (a : ι → G → ℂ) (p : ι → Prop) (γ : ℂ → G) (u z : ℂ) (n : ℕ) :=
  ∀ l : List ι, (∀ i ∈ l, p i) →
    step u n (mass e D F (fun x => b x * mon a l x) ∘ γ) z = 0

theorem FiniteString.add (s : FiniteString F γ u z n) :
    step u n (mass e D F (fun x => f x + g x) ∘ γ) z =
      step u n (mass e D F f ∘ γ) z + step u n (mass e D F g ∘ γ) z := by
  rw [← step_plus]
  exact step_congr fun k t => mass_add (s k t)

theorem FiniteString.scale (s : FiniteString F γ u z n) (c : ℂ) :
    step u n (mass e D F (fun x => c * f x) ∘ γ) z =
      c * step u n (mass e D F f ∘ γ) z := by
  rw [← step_const_mul]
  exact step_congr fun k t => mass_scale (s k t)

theorem MomentsOn.formula (h : MomentsOn e D F b a p γ u z n)
    (s : FiniteString F γ u z n) (t : Formula a p f) :
    MomentsOn e D F (fun x => b x * f x) a p γ u z n := by
  induction t with
  | one => simpa only [mul_one] using h
  | @add f g _ _ m q =>
    intro l b₀
    simp only [mul_add,add_mul]
    rw [s.add,m l b₀,q l b₀,add_zero]
  | @scale f c _ m =>
    intro l b₀
    rw [show (fun x => b x * (c*f x) * mon a l x) =
      fun x => c * (b x * f x * mon a l x) from funext (fun x => by ring)]
    rw [s.scale,m l b₀,mul_zero]
  | @letter f i k _ m =>
    intro l b₀
    have d := m (i::l) (by simpa only [List.forall_mem_cons] using And.intro k b₀)
    rw [show (fun x => b x * (a i x * f x) * mon a l x) =
      fun x => b x * f x * mon a (i::l) x from funext (fun x => by rw [mon_cons];ring)]
    exact d

theorem MomentsOn.reading (h : MomentsOn e D F b a p γ u z n)
    (s : FiniteString F γ u z n) (t : ∀ x y, Level a p x y → f x = f y) :
    step u n (mass e D F (fun x => b x * f x) ∘ γ) z = 0 := by
  let W := ⋃ k : Fin (n+1), preimages F univ (γ (z+k.val • u))
  have w : W.Finite := finite_iUnion fun k => s k.val (Nat.le_of_lt_succ k.isLt)
  obtain ⟨g,q,r⟩ := interpolate (a := a) (p := p) w (fun x _ y _ => t x y)
  have l := h.formula s q [] (by simp)
  simp only [mon_nil,mul_one] at l
  refine Eq.trans (step_congr ?_) l
  intro k hk
  apply mass_congr
  intro x hx
  have b : x ∈ W := mem_iUnion.mpr ⟨⟨k,Nat.lt_succ_iff.mpr hk⟩,mem_univ _,hx⟩
  rw [r b]

theorem MomentsOn.at_level (h : MomentsOn e D F b a p γ u z n)
    (s : FiniteString F γ u z n) (x : G) :
    step u n (aggregate e D F b a p x ∘ γ) z = 0 :=
  h.reading s (fun _ _ => mask_respects)

end QINilpotent.PaperII.Short
