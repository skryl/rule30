import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayCascadeSeen
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayMotionGrow

/-!
Resume a separately programmed motion stream after the last
test. The empty finite remainder runs the periodic growth operation
forever. Both the control and every positive zero report retain the
last decision in that case.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Cascade
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic (Prefix)

variable {x y s : Tape} {n i j k m l t : Nat} {a : Fin 5} {b d : Bool}

open Trio.Logic.Store
open Rule30.Complexity
open Positive (Pin)

variable {α : Type}

variable {z : Nat → Row} {p : Point} {w : Block α} {u : Program α} {r : α → Bool}

theorem Seen.motion (h : Seen z p b (lastTape r w)) :
    ∃x,Frames z p.tick x ∧
      Motion.LiveAt x p.wall ⟨0,b⟩ (Motion.Input.code w) (Motion.Input.data r w) 0 := by
  obtain ⟨x,f,g⟩ := h
  refine ⟨x,f,rfl,g.mark,?_⟩
  rw [g.suffix,←finalLatch,hold,supply,Motion.unchanged]

theorem Seen.observe (e : p.valid) (h : Seen z p b (lastTape r w)) (k : Nat)
    (g : Motion.Legal (Motion.Input.code w) (Motion.Input.data r w) ⟨0,b⟩ k) :
    let t := p.tick+4008*k
    let y := p.site-1842*↑k
    let a := Motion.state (Motion.Input.code w) (Motion.Input.data r w) ⟨0,b⟩ k
    z (t+2499) (y-1049)=decide (a.count=0) ∧
      z (t+12*a.count+9) (y+12*↑a.count-1)=a.bit := by
  obtain ⟨x,f,v⟩ := h.motion
  have l := v.run e.1 g
  have q : (↑(p.tick+4008*k:Nat):Int)-↑(p.wall+5850*k:Nat)=p.site-1842*↑k := by
    unfold Point.site;omega
  exact ⟨l.zero (by have y := e.1;omega) (f.next _) q,l.read (f.next _) q⟩

theorem Seen.signed (e : p.valid) (h : Seen z p b (lastTape r w)) (k : Nat) :
    let c := Motion.Input.code w
    let d := Motion.Input.data r w
    let t := Motion.travel c d 0 b k
    z (p.tick+t+9) (p.site+↑t-5850*↑k-1)=Motion.control c d 0 b k := by
  obtain ⟨x,f,v⟩ := h.motion
  exact v.contact.watch e.1 f rfl k

theorem Seen.grow (e : p.valid) (h : Seen z p b (lastTape r [])) (k : Nat) :
    let t := p.tick+4008*k
    let y := p.site-1842*↑k
    let c := Motion.Input.increase b k
    z (t+2499) (y-1049)=decide (c=0) ∧
      z (t+12*c+9) (y+12*↑c-1)=b := by
  have g : Motion.Legal (Motion.Input.code ([] : Block α)) (Motion.Input.data r []) ⟨0,b⟩ k := by
    intro i l
    rw [Motion.Input.stock [] i (Nat.zero_le _)]
    exact Motion.Input.always _ _ _
  have a : Motion.state (Motion.Input.code ([] : Block α)) (Motion.Input.data r []) ⟨0,b⟩ k=
      ⟨Motion.Input.increase b k,b⟩ := by
    clear g
    induction k with
    | zero => simp [Motion.state,Motion.Input.increase]
    | succ k ih =>
      rw [Motion.state,ih,Motion.Input.stock [] k (Nat.zero_le _),Motion.Input.adjust]
      cases b <;> simp [Motion.Input.increase]
  have q := h.observe e k g
  simp only [a] at q
  exact q

theorem Seen.report (e : p.valid) (h : Seen z p b (lastTape r [])) (k : Nat) :
    z (p.tick+4008*(k+1)+2499) (p.site-1842*↑(k+1:Nat)-1049)=b := by
  rw [(h.grow e (k+1)).1]
  cases b <;> simp [Motion.Input.increase]

end Field.Pair.Prime.SixPulse.Command.Cascade
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
