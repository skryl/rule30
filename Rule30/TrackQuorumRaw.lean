import Rule30.TrackQuorumPulse
import Rule30.Pulse

/-! Compile a prescribed schedule into a single address on every
ordinary tick. Markers have known value. Unknown data readings may
only clear the armed state. The padded bits are real readings of
the rightmost live ray or the adjacent blank exterior. -/
namespace Rule30.TrackQuorum.Raw
open Rotor.Front.Pair.Compass
open Queue (panel)
open Pulse (Word)
open TrackPairRead (Serial.armed)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

inductive Choice where
  | low | high | data (offset : Int)

abbrev Clock := Nat → Choice

def Valid (c : Clock) := ∀t d,c t=.data d → t%3=1

def stride (p : CTS.Program) := (panel p).P

def read (p : CTS.Program) (x : Row) (t : Nat) : Choice → Bool
  | .low => false
  | .high => true
  | .data d => run x (stride p*t) (d+↑(stride p*t))

def strobed (p : CTS.Program) (c : Clock) (x : Row) (t : Nat) := read p x t (c t)

def action (t : Nat) (b : Bool) : Action :=
  if b then if t%3=0 then .arm else if t%3=2 then .test else .clear else .hold

def fixed (p : CTS.Program) (b : Bool) := if b then Queue.stop p else Queue.stop p+1

def select (p : CTS.Program) (t i : Nat) : Choice → Int
  | .low => fixed p (packet .hold i)
  | .high => fixed p (packet (action t true) i)
  | .data d => if i=0 then d else fixed p (packet .hold i)

def position (p : CTS.Program) (c : Clock) (u : Nat) :=
  let t := u/stride p
  select p t (u%stride p) (c t)+↑u

def signal (p : CTS.Program) (c : Clock) (x : Row) (u : Nat) :=
  run x u (position p c u)

theorem spacing (p : CTS.Program) : ∃n : Nat,stride p=4*(n+1) := by
  have a := (panel p).e.active
  let r := (panel p).e.period
  change 0<r at a
  change ∃n : Nat,r*16=4*(n+1)
  exact ⟨4*r-1,by omega⟩

theorem enough (p : CTS.Program) : 4≤stride p := by
  obtain ⟨n,e⟩ := spacing p
  omega

theorem edge (p : CTS.Program) (w : Word) (t : Nat) (b : Bool) :
    run ((Queue.code p).row w) t (fixed p b+t)=b := by
  have u : Rule30.Pulse.Blank ((Queue.code p).row w) (Queue.stop p) := by
    intro i l
    rw [Queue.encoded,Queue.outside p w i (.inr l)]
  cases b
  · exact Rule30.Pulse.front u t (Queue.stop p+1) (by omega)
  change Rule30.Pulse.cell ((Queue.code p).row w) t (Queue.stop p)=true
  have v : Rule30.Pulse.Blank (panel p).e.seed (Queue.stop p) := HeadSplit.above _ _
  rw [Rule30.Pulse.fixed u,Queue.encoded,Queue.prepared]
  change Rule30.Pulse.cell (panel p).e.seed _ (Queue.stop p)=true
  rw [Rule30.Pulse.fixed v]
  change HeadSplit.header (Queue.data p).length _ ((Queue.data p).length+1)=true
  rw [HeadSplit.header,if_pos (.inr rfl)]

theorem sample (p : CTS.Program) (w : Word) {c : Clock} (a : Valid c) (t i : Nat)
    (l : i<stride p) :
    signal p c ((Queue.code p).row w) (stride p*t+i)=
      packet (action t (strobed p c ((Queue.code p).row w) t)) i := by
  have g : 0<stride p := by have := enough p;omega
  rw [signal,position]
  simp only [Nat.mul_add_div g,Nat.div_eq_of_lt l,Nat.add_zero,Nat.mul_add_mod_self_left,
    Nat.mod_eq_of_lt l,strobed]
  cases e : c t with
  | low => exact edge _ _ _ _
  | high => exact edge _ _ _ _
  | data d =>
    have f := a _ _ e
    rw [select]
    unfold action
    rw [if_neg (by omega : ¬t%3=0),if_neg (by omega : ¬t%3=2)]
    by_cases y : i=0
    · subst i
      rw [if_pos rfl,Nat.add_zero]
      cases h : read p ((Queue.code p).row w) t (.data d) <;> exact h
    rw [if_neg y,edge]
    split
    · by_cases z : i<4
      · rcases (show i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl <;> rfl
      simp [packet,z]
    rfl

end Rule30.TrackQuorum.Raw
