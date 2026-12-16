import Rule30.QueueVetoConvoyStation

/-! At every early trial changing the actual third symbol's moving
ray immediately before collision turns a miss into the full packet.
Changing that same one site on the negative trial is ineffective. -/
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

theorem missed (j n : Nat) (l : j≤n) :
    let s := trial false n j
    let c := (ready false n).c
    let d := s.j-31
    result c s s.j=true ∧ edited c s s.j=false ∧
    (∀t≤72, ¬hit (run (result c s) t) d) ∧
    Queue.Tower.Sentry.Canal.First (edited c s) d 72 ∧
    Packet.Has (run (edited c s) 72) (d+1) 16 0xadb := by
  have g := measured false n j (by omega)
  have f := (preserved false n j (by omega)).response
  rw [g.1,g.2,control,decide_eq_true l] at f
  obtain ⟨a,e,p,q⟩ := f
  exact ⟨a,e,p.1 rfl,q.2 rfl⟩

theorem inactive (j n : Nat) (l : j≤n) :
    let s := trial true n j
    let c := (ready true n).c
    let d := s.j-31
    (∀t≤72, ¬hit (run (result c s) t) d) ∧
    (∀t≤72, ¬hit (run (edited c s) t) d) := by
  have g := measured true n j (by omega)
  have f := (preserved true n j (by omega)).response
  rw [g.1,g.2,control,decide_eq_true l] at f
  obtain ⟨_,_,p,q⟩ := f
  exact ⟨p.1 rfl,q.1 rfl⟩

def meetAt (w : Slot) := w.t+flight w.g
def testAt (b : Bool) (n : Nat) (w : Slot) := point b n w.atWire (w.j-31)
def lifted (b : Bool) (n : Nat) (w : Slot) :=
  Duet.change (run (row b n) (meetAt w)) (point b n (meetAt w) w.l) true

variable (b : Bool) (n : Nat)

theorem collision (w : Slot) (i : Int) :
    run (row b n) (meetAt w) (point b n (meetAt w) i)=meeting (ready b n).c w i := by
  rw [physical,meeting,←Ruler.add];rfl

theorem consequence (w : Slot) (t : Nat) (i : Int) :
    run (lifted b n w) (wait (kind w.g)+t) (point b n w.atWire i)=
      run (edited (ready b n).c w) t i := by
  let z := switch (meeting (ready b n).c w) w.j (kind w.g)
  let d := shift b n-↑(meetAt w)
  have e : lifted b n w=Copper.place z d := by
    funext r
    have f (j : Int) : run (row b n) (meetAt w) j=meeting (ready b n).c w (d+j) :=
      by rw [←collision,show point b n (meetAt w) (d+j)=j by unfold point d;omega]
    have l : w.j+↑(span (kind w.g))=w.l := by
      rw [Slot.j,mouth,Int.sub_add_cancel];rfl
    unfold lifted Copper.place z switch
    rw [l]
    by_cases p : r=point b n (meetAt w) w.l
    · rw [p,Duet.change.bit,f,
        show d+point b n (meetAt w) w.l=w.l by unfold point d;omega,Duet.change.bit]
    rw [Duet.change.other _ _ _ p,Duet.change.other _ _ _ (by unfold point at p;unfold d;omega),f]
  rw [e,Copper.translate,edited,Copper.Fuse.shifted,frame,←run_add _ t,
    Nat.add_comm t,show d+point b n w.atWire i=i+↑(wait (kind w.g))
      by unfold d point meetAt Slot.atWire Slot.endAt duration;omega]

theorem blocked (j : Nat) (l : j≤n) :
    let w := trial false n j
    let d := testAt false n w
    (∀t≤72, ¬hit (run (row false n) (w.atWire+t)) d) ∧
    hit (run (lifted false n w) (wait (kind w.g)+72)) d ∧
    Packet.Has (run (lifted false n w) (wait (kind w.g)+72)) (d+1) 16 0xadb := by
  let w := trial false n j
  obtain ⟨_,_,p,q,h⟩ := missed j n l
  have e : testAt false n w+1=point false n w.atWire (w.j-31+1) := by
    unfold testAt point;omega
  refine ⟨?_,?_,?_⟩
  · intro t r
    rw [hit,e,testAt,localRun,localRun]
    exact p t r
  · rw [hit,e,testAt,consequence,consequence]
    exact q.1
  intro i u
  rw [show testAt false n w+1+↑i=point false n w.atWire (w.j-31+1+↑i)
      by unfold testAt point;omega,consequence]
  exact h i u


end Rule30.QueueVeto.Convoy
