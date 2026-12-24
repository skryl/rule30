import Rule30.QueueDialKitePath
import Rule30.QueueDialKiteReturn

/-! A stationary receiver with a moving external comparison network
and two unbounded external reflector distances. Its scheduled output
is exact. No change is made to the Rule 30 field. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Kite
open Pulse (Word)
open Ruler (frame)
local notation "line" => Beacon.code.row
set_option Elab.async false
set_option maxRecDepth 4800
set_option maxHeartbeats 650000

theorem receiver (x : Row) (d t : Nat) :
    east x d (d+6*t) 0=some (packet x d t) :=
  (atOrigin ..).mpr ((receipt ..).mpr rfl)

variable (p : CTS.Program)

def report (x : Row) (n a : Nat) :=
  ∃d t,(run x d 0 && !last x d)=true ∧ (∃f q,path p x d n t f q) ∧
    east x d a 0=some (some 2) ∧ a=d+6*t

def halts (x : Row) := ∃n a,report p x n a

variable (w : Word)

theorem exact (n a : Nat) :
    report p (line w) n a ↔
      ∃t,Pin.report p (Pin.seed w) w.length n t ∧ a=Beacon.delay w+6*t := by
  simp only [report,triggered,atOrigin]
  constructor
  · rintro ⟨d,t,e,⟨f,q,y⟩,l,rfl⟩
    obtain rfl := (Beacon.starts w d).mp e
    have g := (route p w n t q).mp ⟨f,y⟩
    have z := (choice p w n t q g).2.mp ((receipt ..).mp l)
    rw [Beacon.read] at z
    exact ⟨t,⟨(Beacon.reached p w n t).mp ⟨q,g⟩,(Pin.paired ..).mpr z⟩,rfl⟩
  rintro ⟨t,⟨y,z⟩,rfl⟩
  obtain ⟨q,g⟩ := (Beacon.reached p w n t).mpr y
  obtain ⟨f,h⟩ := (route p w n t q).mpr g
  have l := (choice p w n t q g).2.mpr (by rw [Beacon.read];exact (Pin.paired ..).mp z)
  exact ⟨_,t,(Beacon.starts ..).mpr rfl,⟨f,q,h⟩,(receipt ..).mpr l,rfl⟩

theorem unique {n a m b : Nat} (h : report p (line w) n a)
    (g : report p (line w) m b) : n=m ∧ a=b := by
  obtain ⟨t,q,rfl⟩ := (exact ..).mp h
  obtain ⟨u,r,rfl⟩ := (exact ..).mp g
  obtain ⟨e,rfl⟩ := Pin.unique p w q r
  exact ⟨e,rfl⟩

theorem agrees : halts p (line w) ↔ Pin.halts p w := by
  constructor
  · rintro ⟨n,a,h⟩
    obtain ⟨t,q,_⟩ := (exact ..).mp h
    exact ⟨t,n,q⟩
  rintro ⟨t,n,g⟩
  exact ⟨n,_,(exact ..).mpr ⟨t,g,rfl⟩⟩

theorem fixed (p : Two.CM.Table) (s : Two.CM.State) :
    halts Penta.Fixed.source (line (Penta.CM.input p s)) ↔ Two.CM.Terminates p s :=
  (agrees ..).trans (Pin.fixed p s)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Kite
