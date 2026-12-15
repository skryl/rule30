import Rule30.CompassSirenSyntax

/-!
A four-step packet transition with all intermediate queues.
The first operation writes either an ordinary output or the
reserved flag. Consuming a flag writes two more copies.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Siren

open Pulse (Word)
open Plan (Target)
open Seal (state consume)
open CTS (Config next)

def after {q : CTS.Program} (x : Config q) (n : Nat) := iterateSource next x n

theorem add {q : CTS.Program} (x : Config q) (n k : Nat) :
    after x (n+k)=after (after x n) k := by
  induction n generalizing x with
  | zero => rw [Nat.zero_add];rfl
  | succ n ih => rw [Nat.succ_add];exact ih (next x)

theorem zero (p : Target) (j : Nat) (u : Word) :
    next (state p j (false::u))=state p (j+1) u := by
  rw [consume,show Bell.emit p j false=[] from rfl,List.append_nil]

variable (p : Target) (j : Nat) (u : Tape)

def packet := state (target p) (4*j) (render u)

theorem opening (b : Bool) :
    after (packet p j (some b::u)) 1=
    state (target p) (4*j+1)
      (false::false::false::render (u++active p j b)) := by
  change next (state _ _ (b::false::false::false::render u))=_
  rw [consume,main,join];rfl

theorem pulse :
    after (packet p j (none::u)) 1=
    state (target p) (4*j+1) (true::true::false::render u) :=
  zero .. 

theorem duplicate :
    after (packet p j (none::u)) 2=
    state (target p) (4*j+2) (true::false::(render u++flag)) := by
  rw [show 2=1+1 from rfl,add,pulse]
  rw [after,iterateSource,iterateSource]
  rw [consume,aux p j 1 (by decide)];rfl

theorem twice :
    after (packet p j (none::u)) 3=
    state (target p) (4*j+3) (false::render (u++[none,none])) := by
  rw [show 3=2+1 from rfl,add,duplicate]
  rw [after,iterateSource,iterateSource]
  rw [consume,aux p j 2 (by decide),join,List.cons_append,List.append_assoc];rfl

theorem cycle (a : Cell) :
    after (packet p j (a::u)) 4=packet p (j+1) (u++write p j a) := by
  cases a with
  | none =>
    rw [show 4=3+1 from rfl,add,twice]
    rw [after,iterateSource,iterateSource]
    rw [zero,packet,show 4*(j+1)=4*j+3+1 by omega];rfl
  | some b =>
    rw [show 4=1+3 from rfl,add,opening,after,iterateSource,zero,iterateSource,
      zero,iterateSource,zero,iterateSource,packet,show 4*(j+1)=4*j+1+1+1+1 by omega];rfl

theorem midway (a : Cell) (d : Nat) (g : 0<d) (h : d<4) :
    Burst (after (packet p j (a::u)) d).tape ↔ none∈u++write p j a := by
  cases a with
  | none =>
    have f : none∈u++write p j none := by simp [write]
    rw [iff_true_intro f,iff_true]
    rcases (show d=1 ∨ d=2 ∨ d=3 by omega) with rfl|rfl|rfl
    · rw [pulse];exact ⟨[],_,rfl⟩
    · rw [duplicate];simpa [state] using beacon (true::false::render u) []
    rw [twice]
    exact (falseBit _).mpr ((occurs _).mpr f)
  | some b =>
    rcases (show d=1 ∨ d=2 ∨ d=3 by omega) with rfl|rfl|rfl
    · rw [opening]
      simp only [state,falseBit,occurs,write]
    · rw [show 2=1+1 from rfl,add,opening,after,iterateSource,zero,iterateSource]
      simp only [state,falseBit,occurs,write]
    rw [show 3=1+2 from rfl,add,opening,after,iterateSource,zero,iterateSource,
      zero,iterateSource]
    simp only [state,falseBit,occurs,write]

end Rule30.Rotor.Front.Pair.Compass.Siren
