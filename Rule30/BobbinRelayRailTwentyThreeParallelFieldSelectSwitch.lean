import Rule30.BobbinRelayRailTwentyThreeParallelFieldSelectPin

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A diagnostic orbit with just one reassigned bit. Either setting
chooses the corresponding carry and restores the entire unread
stream unchanged. Ordinary execution requires no reassignment.
-/

namespace Field.Select
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

def response (v : Bool) := digits (if v then "2121200212" else "2121201212")

theorem initial (v : Bool) (u : Trace) :
    examine 14 (stateWord v) u [hot,hot] (three.reverse++response v)=true := by
  cases v <;> rfl

theorem adapt (v : Bool) : Works (response v) (register (!v)) finish 3 := by
  cases v
  · exact transit true true
  · exact Works.follow (v:=digits "21221212") (w:=[false]) (k:=1)
      (single (by decide +kernel))
      (Works.follow (v:=digits "12122") (w:=[false]) (k:=1)
        (single (by decide +kernel))
        (Works.follow (v:=digits "20021220002020122") (w:=[false]) (r:=[false]) (k:=0) (l:=1)
          (single (by decide +kernel)) (single (by decide +kernel))))

variable {x y s : Tape} {n i : Nat} {v : Bool}

theorem respond (hn : 2≤n) (h : Setup y n s v) :
    Running (steps y 39) (n+72) 0 (!v) ∧ drop (steps y 39) (n+72)=s := by
  have a := examine_ok (l:=14) hn h.board rfl h.pulses (initial v _)
  obtain ⟨g,m⟩ := Live.split a
  have t : trace (steps y 3) (n+16) 3=three := g
  have u : drop (steps y 3) (n+16)=prefixTape finish (reserve 3 s) := by
    rw [Repeat.before,t,h.tape,continueAt,Repeat.packed]
  obtain ⟨p,j⟩ := packet (adapt v) (by omega) ⟨m⟩ u
  rw [show 39=3+36 by decide,steps_add]
  refine ⟨⟨rfl,j⟩,?_⟩
  have k : drop (steps y 3) (n+72)=reserve 3 s := endStock u
  have r : trace (steps (steps y 3) 36) (n+72) 36=stack 3 := p
  rw [Repeat.before,r,k,reserve,Repeat.packed]

theorem diagnostic (hn : 2≤n) (h : Running x n i false) (d : drop x n=load true s) (v : Bool) :
    let y := RingScan.replace (steps x 9) n v
    Running (steps y 39) (n+72) 0 (!v) ∧ drop (steps y 39) (n+72)=s :=
  respond hn (change (natural hn h d) v hn)

end Field.Select

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
