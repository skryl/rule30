import Rule30.CopperGuardWindow

/-!
The compiled table and Siren's abstract packet update agree.
During a partial pop an existing flag is always visible as a whole
word, since the very first pop of a flag appends a complete copy.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard
open Pulse (Word)
open Plan (Target)
open Seal (state consume)
open Siren (Cell Tape plain active write after add zero)

variable (p : Target) (j : Nat) (u : Tape)

def packet := state (target p) (4*j) (render u)

theorem bare (b : Bool) :
    after (packet p j (some b::u)) 3=
      state (target p) (4*j+3) (b::render u) := by
  change after (state (target p) (4*j) (false::false::true::b::render u)) 3=_
  rw [after,iterateSource,zero,iterateSource,zero,iterateSource,consume,inert,List.append_nil]
  rfl

theorem firstCopy :
    after (packet p j (none::u)) 1=
      state (target p) (4*j+1) (true::true::false::render (u++[none])) := by
  change CTS.next (state (target p) (4*j) (true::true::true::false::render u))=_
  have r : Bell.emit (target p) (4*j) true=flag := aux p j 0 (by decide)
  rw [consume,r,join]
  rfl

theorem secondCopy :
    after (packet p j (none::u)) 2=
      state (target p) (4*j+2) (true::false::render (u++[none,none])) := by
  rw [show 2=1+1 from rfl,add,firstCopy,after,iterateSource,iterateSource,
    consume,aux p j 1 (by decide),join,join,List.cons_append,List.cons_append,List.append_assoc]
  rfl

theorem third :
    after (packet p j (none::u)) 3=
      state (target p) (4*j+3) (false::render (u++[none,none])) := by
  rw [show 3=2+1 from rfl,add,secondCopy,after,iterateSource,iterateSource,
    consume,inert,List.append_nil]

theorem cycle (a : Cell) :
    after (packet p j (a::u)) 4=packet p (j+1) (u++write p j a) := by
  rw [show 4=3+1 from rfl,add]
  cases a with
  | none =>
    rw [third,after,iterateSource,zero,iterateSource,packet,show 4*(j+1)=4*j+3+1 by omega];rfl
  | some b =>
    rw [bare,after,iterateSource,consume,data,iterateSource,packet,join,
      show 4*(j+1)=4*j+3+1 by omega];rfl

theorem midway (a : Cell) (d : Nat) (h : d<4) :
    Has (after (packet p j (a::u)) d).tape none ↔ none∈a::u := by
  by_cases k : d=0
  · subst d;exact complete ..
  cases a with
  | none =>
    rw [iff_true_intro (by simp : none∈(none::u)),iff_true]
    rcases (show d=1 ∨ d=2 ∨ d=3 by omega) with rfl|rfl|rfl
    · rw [firstCopy]
      exact (tail none (u++[none]) none 1 (by decide) (by decide)).mpr (by simp)
    · rw [secondCopy]
      exact (tail none (u++[none,none]) none 2 (by decide) (by decide)).mpr (by simp)
    rw [third]
    exact (tail none (u++[none,none]) none 3 (by decide) (by decide)).mpr (by simp)
  | some b =>
    have e : (after (packet p j (some b::u)) d).tape=(render (some b::u)).drop d := by
      rcases (show d=1 ∨ d=2 ∨ d=3 by omega) with rfl|rfl|rfl
      · rfl
      · rfl
      rw [bare];rfl
    rw [e,tail _ _ _ _ (by omega) h]
    simp

end Rule30.Rotor.Front.Pair.Compass.CopperGuard
