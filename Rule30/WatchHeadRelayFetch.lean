import Rule30.WatchHeadRelayPulse

/-!
The upper board is common to every table of a given output
width. At each substep a single physical gate selects between
its two channels. Both channel signals include the head-one test.
-/
namespace Rule30.HeadRelay
open Rotor.Front.Pair.Compass.Pulse (Word)
open HeadEmitter (Book catalog deck channel source)
open Plan (Target)
open HeadRom (read launch span)

def book (n : Nat) : Book where
  code := fun b i => effect n b i.val
  mask := 0
  mark := 0

def catalogAt (p : Target) := catalog (book (size p)) []
def unit (p : Target) := deck (catalogAt p)
def row (p : Target) (u : Word) (j : Nat) (w : Word) := view p u (unit p) j (launch j w)
def readout (m : Nat) (x : Row) := channel (switch m x) x
def alarm (m : Nat) (x : Row) := switch m x && HeadEmitter.markedAt x

theorem wires (p : Target) (u : Word) (j : Nat) (w : Word) :
    HeadRom.signals (row p u j w)=
      (w.isEmpty,decide (w.head?=some false),decide (w.head?=some true)) := by
  rw [HeadRom.signals,row,upper _ _ _ _ _ _ (by decide),upper _ _ _ _ _ _ (by decide),
    upper _ _ _ _ _ _ (by decide)]
  exact HeadRom.wires _ _ _

theorem empty (p : Target) (u : Word) (j : Nat) (w : Word) :
    row p u j w 12=w.isEmpty := congrArg Prod.fst (wires p u j w)

theorem decision (p : Target) (u : Word) (j : Nat) (w : Word) :
    switch (length p) (row p u j w)=bit p j := trigger ..

theorem tile (p : Target) (u : Word) (j : Nat) (w : Word) (b : Bool)
    (i : Nat) (l : i<(HeadEmitter.record (catalogAt p) b).length) :
    read (channel b (row p u j w)) i=read (HeadRom.state (source (catalogAt p) b) 0 j w) i := by
  rw [HeadEmitter.located]
  have e (k : Nat) : read (row p u j w) k=read (HeadRom.row (unit p) j w) k := by
    rw [HeadRom.read,HeadRom.read,row,HeadRom.row,
      upper _ _ _ _ _ _ (by unfold HeadRom.mark HeadRom.lane;omega),
      upper _ _ _ _ _ _ (by unfold HeadRom.mark HeadRom.lane;omega)]
  rw [e,unit]
  change read (HeadRom.row (deck (catalogAt p)) j w) _=
    read (HeadRom.row (HeadEmitter.record (catalogAt p) b) j w) _
  rw [HeadRom.parallel _ _ _ _ (HeadEmitter.within _ _ _ l),HeadRom.parallel _ _ _ _ l,
    HeadRom.answer,HeadRom.answer,HeadEmitter.entry]

theorem reports (p : Target) (u : Word) (j : Nat) (w : Word) :
    alarm (length p) (row p u j w)=true ↔ Hit p (j,w) := by
  rw [alarm,decision,HeadEmitter.markedAt,
    tile _ _ _ _ _ _ (by unfold HeadEmitter.record HeadRom.program;dsimp;omega),
    HeadRom.alarm,Bool.and_eq_true,decide_eq_true_iff]
  change _ ↔ j%4=0 ∧ bit p j=true ∧ w.head?=some true
  exact ⟨fun ⟨a,b,c⟩ => ⟨c,a,b⟩,fun ⟨c,a,b⟩ => ⟨a,b,c⟩⟩

theorem code (p : Target) (j : Nat) (b : Bool) (w : Word) :
    HeadRom.emit (source (catalogAt p) (bit p j)) j (b::w)=emit p j b := by
  cases b
  · rfl
  change effect (size p) _ (j%4%4)=effect (size p) _ j
  simp [effect]

theorem available (p : Target) (u : Word) (j : Nat) (b : Bool) (w : Word)
    (i : Nat) (l : i≤1+5*span (emit p j b)) :
    read (readout (length p) (row p u j (b::w))) i=
      read (HeadRom.state (source (catalogAt p) (bit p j)) 0 j (b::w)) i := by
  rw [readout,decision]
  apply tile
  have e := HeadRom.fits (source (catalogAt p) (bit p j)) j (b::w)
  rw [code] at e
  unfold HeadEmitter.record HeadRom.program HeadRom.boundary
  dsimp only;omega

theorem endLine (p : Target) (u : Word) (j : Nat) (b : Bool) (w : Word) :
    HeadRom.End (readout (length p) (row p u j (b::w))) (span (emit p j b)) := by
  apply HeadEmitter.endRead (available p u j b w)
  rw [←code p j b w]
  exact HeadRom.size _ _ _ _

theorem field (p : Target) (u : Word) (j : Nat) (b : Bool) (w : Word) (c : Nat)
    (a : 1≤c) (h : c≤2) :
    HeadRom.field (readout (length p) (row p u j (b::w))) (span (emit p j b)) c=
      HeadRom.number (emit p j b) c := by
  rw [HeadEmitter.fieldRead (available p u j b w) c h,←code p j b w]
  exact HeadRom.chosen _ _ _ _ _ a h

end Rule30.HeadRelay
