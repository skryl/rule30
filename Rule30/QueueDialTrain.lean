import Rule30.QueueDialSignal

/-!
Each free digit contributes b0 to the initial word. Ones write
a fresh pair, zeros do not write. A final one guarantees a write
even on the all-zero prefix. With the optional last zero absent,
the first generated head is marked and the whole train drains.
With that zero present, all pairs are regenerated forever.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Train
open Compass.Pulse (Word)
open Flare.Focus.Path (plus live)

def blocks : Word → Word
  | [] => []
  | b::xs => b::false::blocks xs

def ones : Word → Nat
  | [] => 0
  | b::xs => b.toNat+ones xs

def pairs : Nat → Word
  | 0 => []
  | k+1 => true::false::pairs k

def last (v : Bool) : Word := if v then [true] else [true,false]
def input (xs : Word) (v : Bool) := blocks xs ++ last v
def count (xs : Word) := 2*xs.length+1
def generated (xs : Word) := pairs (ones xs+1)
def first (w : Word) := CTS.initial program w
def second (w : Word) : CTS.Config program := ⟨target.mark,w⟩
def source (xs : Word) (v : Bool) := first (input xs v)
def atStep (xs : Word) (v : Bool) (i : Nat) := iterateSource CTS.next (source xs v) i
def clear (c : CTS.Config program) := ¬CTS.halted c ∧ ¬target.marked c

private theorem snoc (n : Nat) : pairs n++[true,false]=pairs (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pairs,List.cons_append,ih]

private theorem firstClear (b : Bool) (w : Word) : clear (first (b::w)) :=
  ⟨fun h => List.cons_ne_nil _ _ h,fun h => (by decide : (0:Nat)≠1) (congrArg Fin.val h.1)⟩

private theorem secondClear (w : Word) : clear (second (false::w)) :=
  ⟨fun h => List.cons_ne_nil _ _ h,fun h => Bool.false_ne_true (Option.some.inj h.2)⟩

private theorem sweep (xs suffix : Word) (k : Nat) :
    let a := first (blocks xs ++ suffix ++ pairs k)
    iterateSource CTS.next a (2*xs.length)=first (suffix++pairs (k+ones xs)) ∧
    ∀ i<2*xs.length,clear (iterateSource CTS.next a i) := by
  induction xs generalizing k with
  | nil => exact ⟨rfl,fun i l => by simp at l⟩
  | cons b xs ih =>
    let y := blocks xs ++ suffix ++ pairs k
    let a := first (b::false::y)
    have m : clear (CTS.next a) := by
      cases b
      · exact secondClear _
      exact secondClear _
    have f : CTS.next (CTS.next a)=first (blocks xs++suffix++pairs (k+b.toNat)) := by
      cases b
      all_goals simp [a,y,first,CTS.initial,CTS.next,program,List.append_assoc,snoc]
    obtain ⟨r,q⟩ := ih (k+b.toNat)
    dsimp only
    rw [List.length_cons,show 2*(xs.length+1)=2+2*xs.length by omega]
    change iterateSource CTS.next a _=_ ∧ ∀i<_,clear (iterateSource CTS.next a i)
    constructor
    · rw [plus,show iterateSource CTS.next a 2=CTS.next (CTS.next a) by rfl,f,r,ones,Nat.add_assoc]
    intro i l
    match i with
    | 0 => exact firstClear _ _
    | 1 => exact m
    | i+2 =>
      rw [show i+2=2+i by omega,plus,show iterateSource CTS.next a 2=CTS.next (CTS.next a) by rfl,f]
      exact q _ (by omega)

variable (xs : Word) (v : Bool)

theorem parent :
    atStep xs v (2*xs.length)=first (last v++pairs (ones xs)) ∧
    ∀ i<2*xs.length,clear (atStep xs v i) := by
  have q := sweep xs (last v) 0
  simp only [pairs,List.append_nil,Nat.zero_add] at q
  exact q

theorem before (i : Nat) (l : i<count xs) : clear (atStep xs v i) := by
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with p|p
  · exact (parent xs v).2 _ p
  rw [p,(parent xs v).1]
  cases v <;> exact firstClear _ _

theorem head : atStep xs v (count xs) =
    second (if v then generated xs else false::generated xs) := by
  rw [count,atStep,plus,←atStep,(parent xs v).1]
  cases v
  · change second (false::(pairs (ones xs)++[true,false]))=second (false::pairs (ones xs+1))
    rw [snoc]
  change second (pairs (ones xs)++[true,false])=second (pairs (ones xs+1))
  rw [snoc]

theorem firstMark : target.marked (atStep xs true (count xs)) := by
  rw [head]
  exact ⟨rfl,rfl⟩

theorem active : live program (input xs v) (count xs+1) := by
  intro i l
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with p|rfl
  · exact (before xs v i p).1
  change ¬CTS.halted (atStep xs v (count xs))
  rw [head]
  cases v <;> exact fun h => List.cons_ne_nil _ _ h

private theorem empty (n : Nat) :
    CTS.halted (iterateSource CTS.next (second (pairs n)) (2*n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2+2*n by omega,plus]
    have e : CTS.next (second (pairs (n+1)))=first (false::pairs n) := by
      simp [second,first,CTS.initial,CTS.next,target,program,pairs]
    rw [show iterateSource CTS.next (second (pairs (n+1))) 2 =
      CTS.next (CTS.next (second (pairs (n+1)))) by rfl,e]
    have r : CTS.next (first (false::pairs n)) = second (pairs n) := by
      simp [second,first,CTS.initial,CTS.next,target,program]
    rw [r]
    exact ih

theorem drain : CTS.halted (atStep xs true (count xs+2*(ones xs+1))) := by
  rw [atStep,plus,←atStep,head,if_pos rfl]
  exact empty _

private theorem loop (n i : Nat) :
    clear (iterateSource CTS.next (second (false::pairs (n+1))) i) := by
  have a : CTS.next (second (false::pairs (n+1)))=first (true::false::pairs n) := by
    simp [second,first,CTS.initial,CTS.next,target,program,pairs]
  have b : CTS.next (first (true::false::pairs n))=second (false::pairs (n+1)) := by
    simp [second,first,CTS.initial,CTS.next,target,program,snoc]
  induction i using Nat.strongRecOn with
  | ind i ih =>
   match i with
   | 0 => exact secondClear _
   | 1 => rw [iterateSource,a];exact firstClear _ _
   | i+2 =>
    rw [show i+2=2+i by omega,plus]
    rw [iterateSource,a,iterateSource,b]
    exact ih _ (by omega)

theorem forever (i : Nat) : clear (atStep xs false i) := by
  by_cases l : i<count xs
  · exact before xs false i l
  rw [show i=count xs+(i-count xs) by omega,atStep,plus,←atStep,head]
  exact loop _ _

theorem sourceOutcome :
    (Halts CTS.next CTS.halted (source xs v) ↔ v=true) ∧
    (Halts CTS.next target.marked (source xs v) ↔ v=true) := by
  cases v
  · exact ⟨iff_of_false (fun ⟨i,h⟩ => (forever xs i).1 h) (by decide),
      iff_of_false (fun ⟨i,h⟩ => (forever xs i).2 h) (by decide)⟩
  exact ⟨iff_of_true ⟨_,drain xs⟩ rfl,iff_of_true ⟨_,firstMark xs⟩ rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Train
