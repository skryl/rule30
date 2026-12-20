import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairDfaBridge

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Any simultaneous four-state update, with an exact physical zero flag on entry. The pulse register and common operand pair return ready for the next instruction after 1002 ticks and 1503 rays.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Dfa
open Link

variable {x s : Tape} {n : Nat} {i : Fin 4} {p : Bits}

abbrev Map := Fin 4 → Fin 4
def table (f : Map) : Table := fun p => outgoing (f (index p))
def pause (s : Tape) := prefixTape Select.finish (reserve 3 s)
def load (f : Map) (s : Tape) := pause (extract (Pair.instruction (table f) (insert s)))

theorem beginAt (hn : 2≤n) (h : Meter.State x n i.val (false,false))
    (d : drop x n=pause s) :
    Meter.probe x n=decide (i.val=0) ∧ Meter.State (steps x 36) (n+56) i.val (false,false) ∧
    drop (steps x 36) (n+56)=s := by
  have g : Meter.Open x n :=
    Meter.opens (s:=prefixTape (parse "000") (reserve 3 s)) d
  have f := h.through (Meter.Part.correct .four (false,false)) hn d
  have y : Meter.State x (n+56) (i.val+3) (false,false) := f
  rw [Nat.add_comm i.val] at y
  have q : trace (steps x 36) (n+56) 36=stack 3 := y.initial.split.1
  have t : drop x (n+56)=reserve 3 s := endStock d
  exact ⟨h.zero hn g,y.delay,by rw [Repeat.before,q,t,reserve,Repeat.packed]⟩

theorem step (f : Fin 4 → Fin 4) (hn : 2≤n) (h : Meter.State x n i.val (false,false))
    (d : drop x n=load f s) :
    Meter.probe x n=decide (i.val=0) ∧
    Meter.State (steps x 1002) (n+1503) (f i).val (false,false) ∧
    drop (steps x 1002) (n+1503)=s := by
  obtain ⟨r,u,t⟩ := beginAt (i:=i) (s:=extract (Pair.instruction (table f) (insert s))) hn h d
  obtain ⟨m,q⟩ := decode (i:=i) (by omega) u t
  obtain ⟨_,g,l⟩ := advance (table f) (by omega) m q
  rw [table,labels] at g
  have e := encode (i:=f i) (by omega) g l
  rw [←steps_add,←steps_add,←steps_add] at e
  exact ⟨r,e⟩

end Dfa

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
