import Rule30.BobbinLogicTailBoundaryPulsePath

/-! A four-mode register and one live command site produce a reset
and a retained secondary pulse. In mode 0 the high command leaves
one pulse. Every other case leaves zero. The new mode and pulse
remain jointly available to any subsequent compatible circuit. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.BoundaryPulse
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n : Nat} {i : Fin 4} {b : Bool}

def entering : Fin 4 → Bits
  | 0 => (false,false)
  | 1 => (true,false)
  | 2 => (false,true)
  | _ => (true,true)

def charge (s : Tape) := prefixTape Meter.Part.u2.word (reserve 10 s)
def port (b : Bool) (s : Tape) := header b (prefixTape body (reserve 26 s))
def load (b : Bool) (s : Tape) := charge (port b s)

theorem start (hn : 2≤n) (h : Mark x n (label (entering i))) (d : drop x n=charge s) :
    Meter.State (steps x 120) (n+186) (armed i) (skew i) ∧
    drop (steps x 120) (n+186)=s := by
  obtain ⟨u,v⟩ := packet (Meter.Part.correct .u2 (entering i)) hn h d
  have g : Meter.State x (n+186) (Meter.Part.u2.gain (entering i))
      (Meter.Part.u2.move (entering i)) := ⟨u,v⟩
  have z : ∀i, Meter.Part.u2.gain (entering i)=10+armed i ∧
      Meter.Part.u2.move (entering i)=skew i := by decide +kernel
  rw [(z i).1,(z i).2] at g
  have r : trace (steps x 120) (n+186) 120=stack 10 := g.initial.split.1
  have t : drop x (n+186)=reserve 10 s := endStock d
  exact ⟨g.delay,by rw [Repeat.before,r,t,reserve,Repeat.packed]⟩

theorem command (d : drop x n=port b s) : x n=(!b) := by
  have e := congrFun d 0
  rw [port,pin] at e
  exact e

theorem output (hn : 2≤n) (h : Meter.State x n (armed i) (skew i))
    (d : drop x n=port b s) :
    Meter.State (steps x 344) (n+516) (request b i).toNat (encode (update b i)) ∧
    drop (steps x 344) (n+516)=s := by
  obtain ⟨a,f⟩ := classify (i:=i) (s:=prefixTape body (reserve 26 s)) hn h d
  obtain ⟨u,v⟩ := packet (collect b i) (by omega) a f
  have g : Meter.State (steps x 32) (n+516)
      (26+(request b i).toNat) (encode (update b i)) := ⟨u,v⟩
  have r : trace (steps (steps x 32) 312) (n+516) 312=stack 26 := g.initial.split.1
  have t : drop (steps x 32) (n+516)=reserve 26 s := endStock f
  rw [show 344=32+312 by decide,steps_add]
  exact ⟨g.delay,by rw [Repeat.before,r,t,reserve,Repeat.packed]⟩

theorem run (hn : 2≤n) (h : Mark x n (label (entering i))) (d : drop x n=load b s) :
    steps x 120 (n+186)=(!b) ∧
    Meter.State (steps x 464) (n+702) (request b i).toNat (encode (update b i)) ∧
    drop (steps x 464) (n+702)=s := by
  obtain ⟨g,e⟩ := start (i:=i) (s:=port b s) hn h d
  rw [show 464=120+344 by decide,steps_add]
  exact ⟨command e,output (i:=i) (by omega) g e⟩

end Field.Pair.BoundaryPulse

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
