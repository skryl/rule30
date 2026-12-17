import Rule30.GridDelayReturn

/-!
A finite interval of generated cells acts as a physical carry from
one storage ray to the next. The two control words are taken from
the ordinary orbit. Each word has a fixed effect on either target
value, even if every cell farther west is changed. The diagnostic
substitution is separate from the autonomous execution.
-/
namespace Rule30.Grid.DelayWord.Ladder
open Transit.Front (Rays)
open Ruler (frame)

variable {x : Row} {p : Nat} {r : Nat → Int}
def delay (p i : Nat) := p*2^i
def phase (x : Row) (p i t m : Nat) := frame x (t+delay p i*m)

def word (x : Row) (p : Nat) (r : Nat → Int) (i t : Nat) (c : Bool) (z : Row) : Row :=
  fun j => if r (i+1)<j ∧ j≤r i then phase x p i t c.toNat j else z j

def mask (x : Row) (p : Nat) (r : Nat → Int) (i t : Nat) :=
  phase x p i t 1 (r (i+1)) ^^ phase x p i t 0 (r (i+1))

def sign (x : Row) (p : Nat) (r : Nat → Int) (i t : Nat) :=
  mask x p r i t ^^ frame x t (r i)

theorem zero (x : Row) (p i t : Nat) : phase x p i t 0=frame x t := by simp [phase]

theorem next (x : Row) (p i t m : Nat) :
    phase x p i t (m+1)=frame (phase x p i t m) (delay p i) := by
  rw [phase,phase,Nat.mul_succ,←Nat.add_assoc,Ruler.add]

theorem stable (h : Rays x p r) (i t m : Nat) :
    ∀ j>r i,phase x p i t m j=frame x t j :=
  fun _ l => h.right i t m l

theorem source (h : Rays x p r) (i t m : Nat) :
    phase x p i t (m+1) (r i)= !phase x p i t m (r i) := by
  rw [phase,phase,Nat.mul_succ,←Nat.add_assoc]
  exact h.flip i _

theorem target (h : Rays x p r) (i t m : Nat) :
    phase x p i t (m+2) (r (i+1))= !phase x p i t m (r (i+1)) := by
  rw [phase,phase,Nat.mul_add,←Nat.add_assoc,delay,Nat.mul_assoc p (2^i) 2,←Nat.pow_succ]
  exact h.flip (i+1) _

theorem alternating (h : Rays x p r) (i t m : Nat) :
    ∀ j>r (i+1),phase x p i t m j=phase x p i t (m%2) j := by
  intro j l
  have z := h.right (i+1) (t+delay p i*(m%2)) (m/2) l
  rw [Nat.pow_succ,←Nat.mul_assoc p, Nat.mul_assoc (p*2^i),Nat.add_assoc,
    delay,←Nat.mul_add,Nat.mod_add_div] at z
  exact z

theorem act (h : Rays x p r) (i t m : Nat) :
    phase x p i t (m+1) (r (i+1))=
      (phase x p i t m (r (i+1)) ^^ phase x p i t m (r i) ^^ sign x p r i t) := by
  induction m with
  | zero =>
    rw [sign,mask,←zero x p i t]
    exact (show ∀ b c d : Bool,b=(c ^^ d ^^ (b ^^ c ^^ d)) by decide) _ _ _
  | succ m ih =>
    rw [target h i t m,source h i t m,ih]
    exact (show ∀ b c d : Bool,(!b)=(b ^^ c ^^ d ^^ (!c) ^^ d) by decide) _ _ _

theorem different (h : Rays x p r) (i t : Nat) :
    phase x p i t false.toNat (r i)≠phase x p i t true.toNat (r i) := by
  have g := source h i t 0
  change phase x p i t 0 (r i)≠phase x p i t (0+1) (r i)
  rw [g]
  cases phase x p i t 0 (r i) <;> decide

theorem orbit (h : Rays x p r) (i t m : Nat) :
    let z := phase x p i t m
    word x p r i t (decide (m%2=1)) z=z := by
  funext j
  unfold word
  split
  next g =>
    rw [show (decide (m%2=1)).toNat=m%2 by
      by_cases q : m%2=1 <;> simp [q] <;> omega]
    exact (alternating h i t m j g.1).symm
  rfl

theorem toggle {z u : Row} {j : Int} (h : ∀ k>j,z k=u k) (t : Nat) :
    frame z t j=(z j ^^ frame u t j ^^ u j) := by
  by_cases b : z j=u j
  · have f : ∀ k≥j,z k=u k := by
      intro k l
      by_cases e : j=k
      · rw [←e,b]
      exact h _ (by omega)
    rw [Ruler.same f _ _ (Int.le_refl _),b]
    exact (show ∀ a b : Bool,a=(b ^^ a ^^ b) by decide) _ _
  have d := (Ruler.front (show Rightmost z u j from ⟨b,h⟩) t).1
  exact (show ∀ a b c d : Bool,a≠b → c≠d → a=(c ^^ b ^^ d) by decide) _ _ _ _ d b

/-- Changing only the generated interval switches the target action
for all initial target values. No assumption is placed on lower cells. -/
theorem replace_word (h : Rays x p r) (i t : Nat) (c : Bool) (z : Row)
    (g : ∀ j>r i,z j=frame x t j) :
    frame (word x p r i t c z) (delay p i) (r (i+1))=
      (z (r (i+1)) ^^ (c ^^ mask x p r i t)) := by
  have f (j : Int) (l : j>r (i+1)) :
      word x p r i t c z j=phase x p i t c.toNat j := by
    rw [word]
    split
    · rfl
    next d => rw [g _ (by omega),stable h _ _ _ _ (by omega)]
  rw [toggle f,←next,word,if_neg (by omega),act h,sign,mask]
  cases c with
  | false =>
    simp only [Bool.toNat_false,zero]
    exact (show ∀ a b c d : Bool,(a ^^ (b ^^ c ^^ (d ^^ b ^^ c)) ^^ b)=
      (a ^^ (false ^^ (d ^^ b))) by decide) _ _ _ _
  | true =>
    rw [Bool.toNat_true,show (1:Nat)=0+1 from rfl,source h,zero]
    exact (show ∀ a b c d : Bool,(a ^^ (d ^^ (!c) ^^ (d ^^ b ^^ c)) ^^ d)=
      (a ^^ (true ^^ (d ^^ b))) by decide) _ _ _ _

theorem exhaustive (h : Rays x p r) (i t n : Nat) (w : Nat → Bool) :
    ∃ m<2^n,∀ d,∀ j<n,phase x p i t (m+2^n*d) (r (i+j))=w j := by
  exact ⟨_,(h.finds i t n w).1,fun d => h.appears i t n d w⟩

end Rule30.Grid.DelayWord.Ladder
