import Rule30.Simulation

/-!
A five-phase cyclic tag rule with a productive orbit. One symbol
of a replenished block can change an arbitrarily late decision.
The phase-three head is high at every opportunity until the exact
instant when a single generated zero remains.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Mill
set_option Elab.async false

abbrev Word := List Bool

def program : CTS.Program where
  size := 5
  positive := by decide
  rules p := [[false,false,false],[false],[false,true,true,true],[],[true,false]][p.val]!

def suffix : Word := [false,true,true,true]
def ordinary : Word := false::suffix
def changed : Word := true::suffix
def product : Word := [true,false]++ordinary
def rowA : Word := [true,false,false,false,false]
def rowB : Word := [false,false,false,false,true]
def zeros : Word := [false,false,false,false,false]

def blocks (v : Word) : Nat → Word
  | 0 => []
  | n+1 => v++blocks v n

def copies := blocks ordinary

def queue (n i : Nat) :=
  if i≤n then copies i++changed++copies (n-i) else copies (n+1)
def input (n i : Nat) := suffix++queue n i
def live (n : Nat) := input n (n+1)
def last (n i : Nat) := 3*n+7+i
def trial (k : Nat) := 5*k+3
def finish (n i : Nat) := trial (last n i)+1

def start (w : Word) := CTS.initial program w
def entry (w : Word) : CTS.Config program := ⟨⟨4,by decide⟩,w⟩
def state (w : Word) (t : Nat) := iterateSource CTS.next (start w) t
def stage (w : Word) (t : Nat) := iterateSource CTS.next (entry w) t

theorem add (s : CTS.Config program) (u v : Nat) :
    iterateSource CTS.next s (u+v)=iterateSource CTS.next (iterateSource CTS.next s u) v := by
  induction u generalizing s with
  | zero => rw [Nat.zero_add];rfl
  | succ u ih => rw [Nat.succ_add,iterateSource,iterateSource,ih]

theorem shift (w : Word) (t : Nat) : stage (false::w) (t+1)=state w t := by
  rw [stage,iterateSource,show CTS.next (entry (false::w))=start w by simp [entry,CTS.next,start,CTS.initial,program];rfl];rfl

theorem join (v : Word) (n k : Nat) : blocks v n++blocks v k=blocks v (n+k) := by
  induction n with
  | zero => rw [blocks,List.nil_append,Nat.zero_add]
  | succ n ih => rw [blocks,List.append_assoc,ih,Nat.succ_add,blocks]

theorem blockLength (v : Word) (k : Nat) : (blocks v k).length=v.length*k := by
  induction k with
  | zero => simp [blocks]
  | succ k ih => rw [blocks,List.length_append,ih,Nat.mul_succ,Nat.add_comm]

theorem length (n i : Nat) : (input n i).length=5*n+9 := by
  unfold input queue copies
  split <;> simp only [List.length_append,blockLength,show ordinary.length=5 from rfl,
    show changed.length=5 from rfl,show suffix.length=4 from rfl] <;> omega

def Pass (w : Word) (n : Nat) (v : Word) :=
  stage w (5*n)=entry v ∧ ∀ k<n,(stage w (5*k+4)).tape.head?=some true

variable {w v y : Word} {n i k : Nat}

theorem Pass.after (h : Pass w n v) (t : Nat) :
    stage w (5*n+t)=stage v t := by
  rw [stage,add,show iterateSource CTS.next _ _=_ from h.1];rfl

theorem Pass.link (h : Pass w n v) (g : Pass v k y) : Pass w (n+k) y := by
  constructor
  · rw [Nat.mul_add,h.after];exact g.1
  intro j l
  by_cases e : j<n
  · exact h.2 j e
  rw [show 5*j+4=5*n+(5*(j-n)+4) by omega,h.after]
  exact g.2 _ (by omega)

theorem none (w : Word) : Pass w 0 w := ⟨rfl,by intro j l;omega⟩

private theorem regular (w : Word) : Pass (ordinary++w) 1 (w++ordinary) := by
  constructor
  · simp [stage,entry,iterateSource,CTS.next,program,ordinary,suffix,List.append_assoc]
    exact ⟨rfl,rfl⟩
  intro j l
  rw [show j=0 by omega];rfl

theorem rotate (n : Nat) (w : Word) : Pass (copies n++w) n (w++copies n) := by
  induction n generalizing w with
  | zero => simpa [copies,blocks] using none w
  | succ n ih =>
    have h := regular (copies n++w)
    rw [List.append_assoc] at h
    have g := h.link (ih (w++ordinary))
    rw [List.append_assoc,show 1+n=n+1 by omega] at g
    exact g

private theorem altered (w : Word) : Pass (changed++w) 1 (w++product) := by
  constructor
  · simp [stage,entry,iterateSource,CTS.next,program,ordinary,changed,suffix,product,List.append_assoc]
    exact ⟨rfl,rfl⟩
  intro j l
  rw [show j=0 by omega];rfl

/-- At the end of the first rotation, the exceptional product is
    at the front and every other input block has been rewritten. -/
theorem rewrite (h : i≤n) :
    Pass (false::input n i) (i+1+1+(n+1)) (product++copies (n+1)) := by
  have e : false::input n i=copies (i+1)++(changed++copies (n-i)) := by
    rw [input,queue,if_pos h,List.append_assoc]
    rfl
  rw [e]
  have a := rotate (i+1) (changed++copies (n-i))
  rw [List.append_assoc,show copies (n-i)++copies (i+1)=copies (n+1) by
    unfold copies;rw [join,show n-i+(i+1)=n+1 by omega]] at a
  exact (a.link (altered _)).link (rotate _ _)

private theorem splitProduct (w : Word) :
    Pass (product++w) 1 ([true,true]++w++[true,false]) := by
  constructor
  · simp [stage,entry,iterateSource,CTS.next,program,ordinary,suffix,product,List.append_assoc]
    exact ⟨rfl,rfl⟩
  intro j l
  rw [show j=0 by omega];rfl

private theorem rotated (w : Word) :
    Pass ([true,true]++(ordinary++w)) 1 ([true,true]++(w++rowA)) := by
  constructor
  · simp [stage,entry,iterateSource,CTS.next,program,ordinary,suffix,rowA,List.append_assoc]
    exact ⟨rfl,rfl⟩
  intro j l
  rw [show j=0 by omega];rfl

theorem convert (n : Nat) (w : Word) :
    Pass ([true,true]++(copies n++w)) n ([true,true]++(w++blocks rowA n)) := by
  induction n generalizing w with
  | zero => simpa [copies,blocks] using none ([true,true]++w)
  | succ n ih =>
    have h := rotated (copies n++w)
    rw [List.append_assoc (copies n)] at h
    have g := h.link (ih (w++rowA))
    rw [List.append_assoc w,show 1+n=n+1 by omega] at g
    exact g

private theorem rotateA (n : Nat) :
    [false,false,false,false]++(blocks rowA n++[true])=blocks rowB (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change rowB++([false,false,false,false]++(blocks rowA n++[true]))=_
    rw [ih];rfl

theorem turn (n : Nat) :
    Pass ([true,true]++([true,false]++blocks rowA n)) 1 (blocks rowB n++zeros) := by
  constructor
  · cases n with
    | zero => rfl
    | succ n =>
      rw [←rotateA]
      change stage ([true,true,true,false,true,false,false,false,false]++blocks rowA n) 5=_
      simp [stage,iterateSource,entry,CTS.next,program,zeros,List.append_assoc]
      exact ⟨rfl,rfl⟩
  intro j l
  rw [show j=0 by omega]
  cases n <;> rfl

theorem drain (n : Nat) (w : Word) : Pass (blocks rowB n++w) n w := by
  induction n with
  | zero => exact none w
  | succ n ih =>
    have a : Pass (blocks rowB (n+1)++w) 1 (blocks rowB n++w) := by
      constructor
      · simp [stage,blocks,rowB,entry,iterateSource,CTS.next,program]
        exact ⟨rfl,rfl⟩
      intro j l;rw [show j=0 by omega];rfl
    have g := a.link ih
    rwa [Nat.add_comm 1 n] at g

theorem finalPass (h : i≤n) : Pass (false::input n i) (last n i) zeros := by
  let m := n+1
  have a := (rewrite h).link (splitProduct _)
  rw [List.append_assoc] at a
  have e := ((a.link (convert m [true,false])).link (turn m)).link (drain m zeros)
  rwa [show i+1+1+(n+1)+1+m+1+m=last n i by unfold m last;omega] at e

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Mill
