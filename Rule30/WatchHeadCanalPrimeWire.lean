import Rule30.WatchHeadCanalPrimeRoute

/-! The generated four-symbol assignment determines one physical
wire. Every one of the sixteen receiver contexts still passes
the current sample. In each context changing site six alone
suffices to force a local trip or veto the entire route. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Prime.Wire

open Watched.Control.Seven.Edge.Sound (Port.permit)

def observed (w : Chime.Input) :=
  if w=Chime.key then 27 else if w=(false,false,false,true) ∨ w=(true,false,false,false)
  then 15 else if w=(false,true,false,false) ∨ w=(true,false,false,true) then 21 else 29

def delay (w : Chime.Input) := if observed w=27 ∨ observed w=15 then 20 else 7
def rest (w : Chime.Input) :=
  if w=Chime.key then 22 else if w=(false,false,false,true) then 35 else
    if w=(true,false,false,false) then 178 else 9

def bits (z : Nat) : Five := Prime.read z
def verifyAt (w : Chime.Input) (t z : Nat) :=
  (number (bits z)==observed w) && accepts (bits z) &&
  (z.testBit 5 == decide (w≠Chime.key)) &&
  inspect sleeps (rest w) t (Chime.put z 5 true) &&
  inspect hot (delay w) t (Chime.put z 5 false)

set_option maxRecDepth 16000
set_option maxHeartbeats 25000000
set_option Elab.async false

theorem checked (w : Chime.Input) : inspect (verifyAt w) 978 170 (Chime.changed w)=true := by
  rcases w with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

variable (n : Nat) (w : Chime.Input)

def station := run (Chime.trialRow n w) 978
def force (v : Bool) := trial (station n w) (site n+6) v

theorem arrive :
    ∃z,verifyAt w 1148 z=true ∧ station n w=lay (site n) 1148 z := by
  obtain ⟨_,z,h,e⟩ := inspected (checked w) (site n)
  rw [station,Chime.physical]
  exact ⟨z,h,e⟩

theorem before : trace (Chime.trialRow n w) (site n) 170 978 := by
  rw [Chime.physical]
  exact (inspected (checked w) (site n)).1

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Prime.Wire
