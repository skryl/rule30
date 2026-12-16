import Rule30.ForwardLoomB75HarborRelay

namespace Rule30.ForwardLoom.B75.Harbor
open Rule30.TagRelay Rule30.TagRelay.Apex
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home.Sixteen (Nibble Ready span code)
open Rule30.Ruler (frame)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
open Rule30.Packet (Has agree evolve)
open Rule30.Plan.Packed (join)
open Rule30.TrackChime hiding span
open Rule30.TrackChime.Trio (State)
open Rule30.HiddenTile.Ivy.Bud (Stored)
set_option Elab.async false
set_option maxHeartbeats 2000000

/-! The physical state is initialized by the transmitted pulse.
Subsequent inputs are read directly from x=17, with no editing
or further synchronization hypotheses. -/

open Beacon.Long (test count)

structure Config where
  policy : Diagonal.Policy
  origin : Nat
  lane : Lane
  pads : Nat
  extra : Nat

namespace Config

def clock (c : Config) (m : Nat) := Diagonal.mode c.origin m
def west (c : Config) := terminal c.lane
  (program c.policy c.origin (Diagonal.control c.policy c.origin 1))
def epoch (c : Config) := time c.pads c.extra+1035661
def tail (c : Config) (x : Row) := run x c.epoch
def Loaded (c : Config) (x : Row) := Sent x c.west c.pads c.extra
def row (c : Config) (b : Bool) (east : Row) := launch c.pads c.extra c.west b east

def event (c : Config) (x : Row) : Nat → Bool
  | 0 => payload x c.extra
  | n+1 => Diagonal.data (c.tail x) n

def reg (c : Config) (x : Row) : Nat → State
  | 0 => state c.lane
  | n+1 => c.policy.next (c.clock n) (c.reg x n) (c.event x n)

def fired (c : Config) (x : Row) := ∃n,c.reg x (n+1)=3

variable {c : Config} {x : Row} {n m : Nat}

theorem start (c : Config) (b : Bool) (east : Row) : c.Loaded (c.row b east) := sent ..

theorem first (g : c.Loaded x) :
    run x (time c.pads c.extra+662) 17=c.event x 0 ∧
    run x (time c.pads c.extra+663) 17=true :=
  received (a:=c.lane) (y:=program c.policy c.origin
    (Diagonal.control c.policy c.origin 1)) g

theorem enter (g : c.Loaded x) :
    Ready (c.tail x) (Diagonal.control c.policy c.origin 1) (Diagonal.encode (c.reg x 1)) := by
  rw [tail,epoch,run_add]
  exact update (p:=c.policy) (d:=c.origin) (a:=c.lane) (packet g)

theorem visit (g : c.Loaded x) (m : Nat) :
    Ready (run (c.tail x) (1048576*m)) (Diagonal.control c.policy c.origin (m+1))
      (Diagonal.encode (c.reg x (m+1))) := by
  induction m with
  | zero => rw [Nat.mul_zero,run];exact enter g
  | succ m ih =>
    rw [Nat.mul_succ,run_add,reg,event,Diagonal.data,run_add]
    exact Diagonal.step (p:=c.policy) (h:=c.clock (m+1)) (s:=c.reg x (m+1))
      ⟨ih.base.trans (Diagonal.released (p:=c.policy) c.origin _),ih.word⟩

theorem loaded (g : c.Loaded x) (m : Nat) :
    Ready (run (c.tail x) (1048576*m)) (Diagonal.tape c.policy c.origin (m+1)
      (Diagonal.control c.policy c.origin (m+2))) (Diagonal.encode (c.reg x (m+1))) :=
  ⟨(visit g m).base.trans (Diagonal.released (p:=c.policy) c.origin _),(visit g m).word⟩

theorem channel (g : c.Loaded x) (m : Nat) :
    c.event x (m+1)=Diagonal.activeBit (c.reg x (m+1))
      (Diagonal.cue (run (c.tail x) (1048576*m)) (c.reg x (m+1))) ∧
    Diagonal.enable (c.tail x) m=decide (c.reg x (m+1)≠3) := by
  rw [event,Diagonal.data,Diagonal.enable,run_add,run_add]
  exact Diagonal.report (loaded g m)

theorem holds (e : c.reg x m=3) (l : m≤n) : c.reg x n=3 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
  induction r with
  | zero => exact e
  | succ r ih => rw [←Nat.add_assoc,reg,ih (by omega),c.policy.closed]

theorem watch (g : c.Loaded x) (dense : Bool) (m u : Nat) (l : u<1048576) :
    test count dense (c.tail x) (1048576*m+u) ↔ c.reg x (m+1)=3 ∧ u=15679 := by
  have b := Diagonal.blank (loaded g (m+1))
  rw [Nat.mul_succ,run_add] at b
  rw [Beacon.Long.shift]
  exact Diagonal.detector (loaded g m) b _ l

theorem sensor (g : c.Loaded x) (dense : Bool) (t : Nat) :
    test count dense x (c.epoch+t) ↔ ∃m,t=1048576*m+15679 ∧ c.reg x (m+1)=3 := by
  rw [Beacon.Long.shift]
  constructor
  · intro a
    obtain ⟨p,q⟩ := (watch g dense (t/1048576) (t%1048576) (by omega)).mp
      (by rw [Nat.div_add_mod];exact a)
    exact ⟨_,by omega,p⟩
  rintro ⟨m,rfl,p⟩
  exact (watch g _ _ _ (by decide)).mpr ⟨p,rfl⟩

end Config

end Rule30.ForwardLoom.B75.Harbor
