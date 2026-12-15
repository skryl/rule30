import Rule30.CompassBellCrestRibbonWire

/-!
In the third appendant, put q additional triples 101 after 01.
Reading 101 returns q+1 copies. A positive q thus admits genuinely
unbounded silent queues. At q=0 we recover the Ribbon table.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Growth
open Pulse (Word)
open Queue.Flare.Relay (copies block count)
open CTS (Config initial next)

def program (q : Nat) : CTS.Program where
  size := 3
  positive := by decide
  rules i := if i.val=2 then [false,true]++copies q else [true]

def target (q : Nat) : Plan.Target where
  prog := program q
  mark := ⟨1,by change 1<3;decide⟩
  width := 2+3*q
  expands := by omega
  fits := by
    intro i
    change (if i.val=2 then [false,true]++copies q else [true]).length≤_
    split
    · rw [List.length_append,count];exact Nat.le_refl _
    simp;omega

def state (q : Nat) (w : Word) (j : Nat) := iterateSource next (initial (program q) w) j
def Active (q : Nat) (s : Config (program q)) := ¬CTS.halted s ∧ ¬(target q).marked s
def Safe (q : Nat) (w : Word) := ∀ j, ¬(target q).marked (state q w j)
def Hit (q : Nat) (w : Word) (t : Nat) :=
  (∀ j<t, Active q (state q w j)) ∧ (target q).marked (state q w t)
def Trip (q : Nat) (w : Word) (n : Nat) (u : Word) :=
  state q w (3*n)=initial (program q) u ∧ ∀ j<3*n, Active q (state q w j)

variable {q r m n : Nat} {w u v : Word}

theorem plus (s : Config (program q)) (i j : Nat) :
    iterateSource next s (i+j)=iterateSource next (iterateSource next s i) j := by
  induction i generalizing s with
  | zero => rw [Nat.zero_add];rfl
  | succ i ih => rw [Nat.succ_add,iterateSource,iterateSource,ih]

theorem nextState (q : Nat) (w : Word) (j : Nat) :
    state q w (j+1)=next (state q w j) := plus _ _ 1

theorem Trip.after (a : Trip q w n u) (j : Nat) :
    state q w (3*n+j)=state q u j := by
  rw [state,plus,show iterateSource next _ (3*n)=_ from a.1];rfl

theorem Trip.extend (a : Trip q w n u) (b : Trip q u m v) : Trip q w (n+m) v := by
  rw [Trip,Nat.mul_add]
  refine ⟨(a.after _).trans b.1,?_⟩
  intro j l
  by_cases z : j<3*n
  · exact a.2 _ z
  rw [show j=3*n+(j-3*n) by omega,a.after]
  exact b.2 _ (by omega)

theorem Trip.through (a : Trip q w n u) (b : Safe q u) : Safe q w := by
  intro j
  by_cases z : j<3*n
  · exact (a.2 _ z).2
  rw [show j=3*n+(j-3*n) by omega,a.after]
  exact b _

theorem Trip.hit (a : Trip q w n u) (b : Hit q u (3*m+1)) : Hit q w (3*(n+m)+1) := by
  rw [Hit,Nat.mul_add,Nat.add_assoc,a.after]
  refine ⟨?_,b.2⟩
  intro j l
  by_cases z : j<3*n
  · exact a.2 _ z
  rw [show j=3*n+(j-3*n) by omega,a.after]
  exact b.1 _ (by omega)

def left (x : Bool) : Word := if x then [true] else []
def right (q : Nat) (z : Bool) : Word := if z then [false,true]++copies q else []

theorem step3 (q : Nat) (x z : Bool) (w : Word) :
    Trip q (x::false::z::w) 1 (w++(left x++right q z)) := by
  constructor
  · cases x <;> cases z <;>
      simp [state,initial,iterateSource,next,program,left,right,List.append_assoc]
  intro j h
  rcases show j=0 ∨ j=1 ∨ j=2 by omega with rfl|rfl|rfl
  · exact ⟨(by intro e;cases e),fun s => (by have g : (0:Nat)=1 := congrArg Fin.val s.1;omega)⟩
  · cases x <;> exact ⟨(by intro e;cases e),fun s => (by have g : some false=some true := s.2;contradiction)⟩
  cases x <;> exact ⟨(by intro e;cases e),fun s => (by have g : (2:Nat)=1 := congrArg Fin.val s.1;omega)⟩

theorem append (m n : Nat) : copies m++copies n=copies (m+n) := by
  induction m with
  | zero => rw [copies,List.nil_append,Nat.zero_add]
  | succ m ih => rw [copies,List.append_assoc,ih,Nat.succ_add];rfl

theorem grow (q m : Nat) : Trip q (copies (m+1)) 1 (copies (m+q+1)) := by
  have e : Trip q (copies (m+1)) 1 (copies m++copies (q+1)) := step3 q true true (copies m)
  rw [append,←Nat.add_assoc] at e
  exact e

theorem cycles (q m n : Nat) :
    Trip q (copies (m+1)) n (copies (m+n*q+1)) := by
  induction n with
  | zero => exact ⟨by simp [state,iterateSource],fun _ l => by omega⟩
  | succ n ih =>
    rw [Nat.succ_mul,←Nat.add_assoc]
    exact ih.extend (grow q _)

theorem growing (q m n : Nat) :
    (state q (copies (m+1)) (3*n)).tape.length=3*(m+n*q+1) := by
  rw [(cycles q m n).1]
  exact count _

theorem unbounded (q : Nat) (a : 0<q) (m : Nat) (b : Nat) :
    ∃ j, b<(state q (copies (m+1)) j).tape.length := by
  refine ⟨3*b,?_⟩
  rw [growing]
  have e := Nat.mul_le_mul_left b (show 1≤q by omega)
  rw [Nat.mul_one] at e
  omega

theorem live (q m j : Nat) : Active q (state q (copies (m+1)) j) :=
  (cycles q m (j+1)).2 _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Growth
