import Rule30.DoubleTapeThreeShortCheck

/-! For a fixed dispatch, choose nine single-flag keys. Two leading 1s
restore the input trit and are the only occurrences of the delimiter. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Short
open Rule30.Two
set_option Elab.async false

open PairTest (Dispatch)
variable {x y : Bool} {g : Dispatch}

def word (g : Dispatch) (x y : Bool) (j : Nat) :=
  (book j).key (serial g) x y

def applyWord (g : Dispatch) (x y : Bool) (q : State) : Nat → State
  | 0 => q
  | j+1 => next (word g x y j) (applyWord g x y q j)

theorem lane (g : Dispatch) (x y : Bool) (q : State) (j : Nat) :
    applyWord g x y q j=(follow x y q j).read (serial g) := by
  induction j with
  | zero => exact (Lane.initial q (bounded g)).symm
  | succ j ih =>
    rw [applyWord,ih,follow,Lane.transition _ _ (bounded g),column,
      Op.physical _ _ _ (bounded g)]
    rfl

def merge (g : Dispatch) (x y : Bool) (q : State) := applyWord g x y q 9

theorem correct (g : Dispatch) (x y : Bool) (q : State) (l : q≠2) :
    merge g x y q=(g x).value y q := by
  rw [merge,lane,outputs x y q l,target_read g x y q l]

theorem independent (g : Dispatch) (j : Nat) :
    (∀ x y z, word g x y j=word g x z j) ∨ (∀ x y z, word g x y j=word g z y j) := by
  cases a : (book j).axis.testBit (serial g)
  · left;intro x y z;simp [word,Op.key,Op.flag,a]
  right;intro x y z;simp [word,Op.key,Op.flag,a]

theorem isOne (g : Dispatch) (x y : Bool) (j : Nat) :
    word g x y j=1 ↔ (column x y j).one.testBit (serial g)=true := by
  rw [word,←Op.physical _ _ _ (bounded g)]
  change (column x y j).read (serial g)=1 ↔ _
  generalize column x y j=k
  unfold Lane.read
  split
  · simp_all
  split <;> simp_all

theorem unmarked (g : Dispatch) (x y : Bool) :
    word g x y 0≠1 ∧ word g x y 8≠1 ∧
      ∀ j<8, ¬(word g x y j=1 ∧ word g x y (j+1)=1) := by
  obtain ⟨a,b,c⟩ := clean x y
  simp only [ne_eq,isOne,a,b,Nat.zero_testBit,Bool.false_eq_true,not_false_eq_true,true_and]
  intro j h d
  have u := congrArg (fun z : Nat => z.testBit (serial g)) (c ⟨j,h⟩)
  simp [d.1,d.2] at u

def cell (g : Dispatch) (x y : Bool) (r : Nat) : Key :=
  if r<2 then 1 else word g x y (r-2)

theorem edge (g : Dispatch) (x y : Bool) : cell g x y 10≠1 :=
  (unmarked g x y).2.1

theorem marked (g : Dispatch) (x y : Bool) (i : Nat) (h : i<10) :
    (cell g x y i=1 ∧ cell g x y (i+1)=1) ↔ i=0 := by
  obtain ⟨a,_,b⟩ := unmarked g x y
  match i with
  | 0 => exact iff_of_true ⟨rfl,rfl⟩ rfl
  | 1 => exact iff_of_false (fun u => a u.2) (by decide)
  | j+2 => exact iff_of_false (b j (by omega)) (by omega)

theorem move {s : Script} (g : Dispatch) (x y : Bool) (q : State) (i : Nat)
    (h : ∀ r<11, s (i+r)=cell g x y r) :
    state s q (i+11)=merge g x y (state s q i) := by
  have e (j : Nat) (l : j≤9) :
      state s q (i+2+j)=applyWord g x y (state s q i) j := by
    induction j with
    | zero =>
      rw [Nat.add_zero,state,state,h 1 (by decide),show s i=1 from h 0 (by decide)]
      exact (show ∀ v : State, next 1 (next 1 v)=v by decide) _
    | succ j ih =>
      rw [←Nat.add_assoc,state,ih (by omega),show i+2+j=i+(j+2) by omega,
        h _ (by omega),applyWord]
      rfl
  exact e 9 (by decide)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Short
