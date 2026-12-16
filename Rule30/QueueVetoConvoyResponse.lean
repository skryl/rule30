import Rule30.QueueVetoConvoyReplay

/-! Two independently controllable one-cell diagnostics. One is
on the original flag tap before its flight, the other on the
generated control tap when they meet. Neither edit is made in
the successful ordinary run. -/
namespace Rule30.QueueVeto.Convoy
open Rotor.Front.Pair.Compass hiding after
open Queue.Tower.Sentry.Canal hiding First
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Siren (packet Tape Cell plain after)
set_option maxRecDepth 8192
open Delivery (flight kind toe mouth duration wait span Passage Ready value
  Stock response switch)
open CyclicScan

namespace Slot
variable (w : Slot) (p q : Bool)

def firstEdit := Duet.change (frame w.seed w.t) w.r p
def arrival := frame (w.firstEdit p) (flight w.g)
def secondEdit := Duet.change (w.arrival p) w.l q
def finalRow := frame (w.secondEdit p q) (wait (kind w.g))

theorem altered : w.firstEdit p w.r=(w.a ^^ p) ∧
    ∀i<w.r,w.firstEdit p i=frame w.seed w.t i := by
  refine ⟨?_,fun i h => Duet.change.other _ _ _ (by omega)⟩
  rw [firstEdit,Duet.change.bit,w.path.head]

theorem sent : Passage (w.firstEdit p) w.r w.g (w.a ^^ p) w.b :=
  w.path.redirect (w.altered p).1 (w.altered p).2

theorem arrived : Ready (w.arrival p) w.j (kind w.g) (w.a ^^ p) w.b :=
  (w.sent p).meet

theorem changeControl :
    w.secondEdit p true=switch (w.arrival p) w.j (kind w.g) := by
  rw [secondEdit,switch,j,mouth,Int.sub_add_cancel];rfl

theorem hold : ∀i<w.j,w.finalRow p q i=frame w.seed w.atWire i := by
  intro i h
  have e : w.finalRow p false i=frame w.seed w.atWire i := by
    have g := w.path.west (w.altered p).1 (w.altered p).2 i h
    rw [←Ruler.add,Delivery.duration,Ruler.add] at g
    exact g
  cases q
  · exact e
  rw [finalRow,w.changeControl,(w.arrived p).retained _ (Nat.le_refl _) _ h]
  exact e

theorem reply : Coupler.Panel (w.finalRow p q) (w.j-31) ∧
    w.finalRow p q w.j=value (w.a ^^ p) (w.b ^^ q) := by
  refine ⟨w.setup.free (fun i l => w.hold p q i (by omega)),?_⟩
  cases q
  · rw [Bool.xor_false];exact (w.arrived p).output
  rw [finalRow,w.changeControl,Bool.xor_true]
  exact (w.arrived p).swapped.output

end Slot

variable (b : Bool) (n : Nat) (p q : Bool)

def outgoing := Duet.change (run (row b n) (last b n).t)
  (point b n (last b n).t (last b n).r) p
def received := Duet.change (run (outgoing b n p) (flight (last b n).g))
  (point b n (meetAt (last b n)) (last b n).l) q
def diagnostic (t : Nat) :=
  let w := last b n
  if t<w.t then run (row b n) t
  else if t<meetAt w then run (outgoing b n p) (t-w.t)
  else run (received b n p q) (t-meetAt w)

private theorem transmit {x y : Row} {u : Nat} (i : Int) (z : Bool)
    (h : ∀j,x (point b n u j)=y j) (k : Nat) (j : Int) :
    run (Duet.change x (point b n u i) z) k (point b n (u+k) j)=
      frame (Duet.change y i z) k j := by
  have g : Duet.change x (point b n u i) z=Copper.place (Duet.change y i z)
      (shift b n-↑u) := by
    funext r
    have f : x r=y (shift b n-↑u+r) := by
      rw [←h,show point b n u (shift b n-↑u+r)=r by unfold point;omega]
    rw [Copper.place]
    by_cases a : r=point b n u i
    · rw [a,Duet.change.bit,h,show shift b n-↑u+point b n u i=i by unfold point;omega,
        Duet.change.bit]
    rw [Duet.change.other _ _ _ a,Duet.change.other _ _ _ (by unfold point at a;omega),f]
  rw [g,Copper.translate,frame,point]
  congr 1
  omega

theorem outgoing_eq (k : Nat) (j : Int) :
    let w := last b n
    run (outgoing b n p) k (point b n (w.t+k) j)=frame (w.firstEdit p) k j :=
  transmit b n _ _ (physical b n _) k j

theorem received_eq (j : Int) :
    let w := last b n
    run (received b n p q) (wait (kind w.g)) (point b n w.atWire j)=
      w.finalRow p q j := by
  let w := last b n
  have e : w.atWire=meetAt w+wait (kind w.g) := by
    unfold Slot.atWire Slot.endAt meetAt duration;omega
  dsimp only
  rw [e]
  exact transmit b n w.l q (u:=meetAt w) (y:=w.arrival p)
    (outgoing_eq b n p (flight w.g)) _ j

end Rule30.QueueVeto.Convoy
