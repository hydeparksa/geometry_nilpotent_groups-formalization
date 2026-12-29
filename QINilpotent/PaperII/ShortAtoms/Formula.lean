module

public import QINilpotent.PaperII.ShortDifference.Basic

/-! Polynomial readings in an arbitrary collection of complex functions separate their joint levels on any finite set. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff

variable {G ι : Type*} {a : ι → G → ℂ} {p : ι → Prop}
    {f g : G → ℂ} {W : Set G} {x y : G}

noncomputable def mon (a : ι → G → ℂ) : List ι → G → ℂ
  | [] => fun _ => 1
  | i::l => fun x => a i x * mon a l x

theorem mon_nil (a : ι → G → ℂ) (x : G) : mon a [] x = 1 := rfl
theorem mon_cons (a : ι → G → ℂ) (i : ι) (l : List ι) (x : G) :
    mon a (i::l) x = a i x * mon a l x := rfl

theorem mon_append (a : ι → G → ℂ) (l r : List ι) (x : G) :
    mon a (l++r) x = mon a l x * mon a r x := by
  induction l with
  | nil => simp [mon]
  | cons i l ih => simp only [List.cons_append,mon_cons,ih,mul_assoc]

def Level (a : ι → G → ℂ) (p : ι → Prop) (x y : G) := ∀ i, p i → a i x = a i y

theorem Level.refl (a : ι → G → ℂ) (p : ι → Prop) (x : G) : Level a p x x := fun _ _ => rfl

theorem Level.symm (h : Level a p x y) : Level a p y x := fun i b => (h i b).symm

theorem Level.trans {z : G} (h : Level a p x y) (k : Level a p y z) : Level a p x z :=
  fun i b => (h i b).trans (k i b)

theorem Level.mon_eq (h : Level a p x y) (l : List ι) (b : ∀ i ∈ l, p i) :
    mon a l x = mon a l y := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [mon_cons,mon_cons,h _ (b i (by simp)),ih (fun j m => b j (by simp [m]))]

inductive Formula (a : ι → G → ℂ) (p : ι → Prop) : (G → ℂ) → Prop
  | one : Formula a p (fun _ => 1)
  | add {f g : G → ℂ} : Formula a p f → Formula a p g → Formula a p (fun x => f x + g x)
  | scale {f : G → ℂ} (c : ℂ) : Formula a p f → Formula a p (fun x => c * f x)
  | letter {f : G → ℂ} {i : ι} : p i → Formula a p f → Formula a p (fun x => a i x * f x)

theorem Formula.level (h : Formula a p f) (t : Level a p x y) : f x = f y := by
  induction h with
  | one => rfl
  | add _ _ h k => exact congrArg₂ (· + ·) h k
  | scale _ _ h => exact congrArg (_ * ·) h
  | letter i _ h => exact congrArg₂ (· * ·) (t _ i) h

theorem Formula.separator (s : W.Finite) (b : ∀ z ∈ W, ¬Level a p x z) :
    ∃ f, Formula a p f ∧ f x ≠ 0 ∧ ∀ z ∈ W, f z = 0 := by
  induction W, s using Set.Finite.induction_on with
  | empty => exact ⟨_,.one,one_ne_zero,by simp⟩
  | @insert y W _ _ ih =>
    obtain ⟨g,q,v,d⟩ := ih (fun z hz => b _ (mem_insert_of_mem _ hz))
    have c := b y (mem_insert _ _)
    unfold Level at c
    push Not at c
    obtain ⟨i,h,m⟩ := c
    refine ⟨_,.add (.letter h q) (.scale (-a i y) q),?_,?_⟩
    · rw [← add_mul,← sub_eq_add_neg]
      exact mul_ne_zero (sub_ne_zero.mpr m) v
    rintro z (rfl|hz)
    · rw [neg_mul,add_neg_cancel]
    simp [d _ hz]

theorem eqOn_insert : EqOn f g (insert x W) ↔ f x = g x ∧ EqOn f g W := by
  constructor
  · intro h
    exact ⟨h (mem_insert _ _),fun _ m => h (mem_insert_of_mem _ m)⟩
  rintro ⟨h,k⟩ z (rfl|m)
  · exact h
  exact k m

theorem interpolate (s : W.Finite) (b : ∀ x ∈ W, ∀ y ∈ W, Level a p x y → f x = f y) :
    ∃ g, Formula a p g ∧ EqOn g f W := by
  induction W, s using Set.Finite.induction_on with
  | empty => exact ⟨_,.one,eqOn_empty _ _⟩
  | @insert x W _ t ih =>
    obtain ⟨g,q,d⟩ := ih (fun z hz w hw => b _ (mem_insert_of_mem _ hz) _ (mem_insert_of_mem _ hw))
    by_cases h : ∃ y ∈ W, Level a p x y
    · obtain ⟨y,m,k⟩ := h
      exact ⟨g,q,eqOn_insert.mpr ⟨(q.level k).trans ((d m).trans
        (b x (mem_insert _ _) y (mem_insert_of_mem _ m) k).symm),d⟩⟩
    push Not at h
    obtain ⟨u,r,v,z⟩ := Formula.separator t h
    refine ⟨_,.add q (.scale ((f x - g x) / u x) r),eqOn_insert.mpr ⟨?_,?_⟩⟩
    · rw [div_mul_cancel₀ _ v,add_sub_cancel]
    intro y m
    simp only [z _ m,mul_zero,add_zero,d m]

end QINilpotent.PaperII.Short
