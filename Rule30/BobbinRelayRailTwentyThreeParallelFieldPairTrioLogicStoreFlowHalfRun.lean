import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicStoreFlowHalfClean

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
One record divides a live count in 0..5 by two. A fresh instruction can consume both the quotient and the remainder.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

namespace Logic

variable {α : Type}

namespace Store

namespace Flow

namespace Half
open Field.Crystal

def receiver (s : Tape) := assemble clean (reserve 8 s)
def gate (s : Tape) := Aligned.boot (Field.Crystal.plate 82 block preamble (receiver s))
def load (s : Tape) := gate (Project.select Prod.snd (reserve 14 s))

def odd (i : Nat) : Bool := decide (i%2=1)

theorem remainder (hi : i≤5) : (code i).2=odd i := by
  have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases e with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem normalize (hi : i≤5) (hn : 2≤n) (h : Future x n (tail i))
    (d : drop x n=receiver s) :
    Meter.State (steps x 96) (n+154) (i/2) (code i) ∧ drop (steps x 96) (n+154)=s := by
  have g := back hi
  have u : Meter.State x (n+154) (8+i/2) (code i) := by
    obtain ⟨q,m⟩ := g.issue (s:=reserve 8 s) hn ⟨h⟩ d
    exact ⟨q,m⟩
  have t : drop x (n+154)=reserve 8 s := g.after d
  have q : trace (steps x 96) (n+154) 96=stack 8 := u.initial.split.1
  exact ⟨u.delay,by rw [Repeat.before,q,t,reserve,Repeat.packed]⟩

theorem divide (hi : i≤5) (hn : 2≤n) (h : Running x n i false)
    (d : drop x n=gate s) :
    Meter.State (steps x 239) (n+332) (i/2) (code i) ∧ drop (steps x 239) (n+332)=s := by
  rw [gate] at d
  obtain ⟨p,q⟩ := Aligned.launch hn h d
  obtain ⟨e,t⟩ := Piece.clock (front hi) (by omega) p q
  have u := normalize hi (by omega) e t
  rw [←steps_add,←steps_add] at u
  exact u

theorem run (hi : i≤5) (hn : 2≤n) (h : Running x n i false)
    (d : drop x n=load s) :
    Running (steps x 407) (n+586) (i/2) (odd i) ∧ drop (steps x 407) (n+586)=s := by
  rw [load] at d
  obtain ⟨p,q⟩ := divide hi hn h d
  obtain ⟨u,t⟩ := Project.raw Prod.snd (by omega) p q
  rw [Nat.add_comm (i/2),remainder hi] at u
  have k : trace (steps (steps x 239) 168) (n+332+254) 168=stack 14 := u.pulses.split.1
  have out := u.delay
  have f : drop (steps (steps x 239) 168) (n+332+254)=s := by
    rw [Repeat.before,k,t,reserve,Repeat.packed]
  rw [←steps_add] at out f
  exact ⟨out,f⟩

theorem dispatch (o : Op) (a : Bool) (hi : i≤5) (hn : 2≤n) (h : Running x n i false)
    (d : drop x n=load (o.stock a s)) (ok : o.allowed (i/2) (odd i) a) :
    Running (steps x 4043) (n+5894) (o.update (i/2) (odd i) a) (o.next (odd i,a)) ∧
    drop (steps x 4043) (n+5894)=s := by
  obtain ⟨p,q⟩ := run hi hn h d
  have u := o.step (by omega) p q ok
  rw [←steps_add] at u
  exact u

end Half

end Flow

end Store

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
