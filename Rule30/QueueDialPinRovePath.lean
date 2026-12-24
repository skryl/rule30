import Rule30.QueueDialPinRoveRead
import Rule30.QueueDialPinPath

/-! The search starts at the side pair carried by the observer from the previous command. The phase and two unbounded widths determine the waiting intervals. The address is never computed from a reference orbit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Pin.Rove
open Pulse (Word)
open Ruler (frame)
open Fast (Clock)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

local notation "flow" => HiddenTile.Ivy.Fifo.line

def walk (p : CTS.Program) (x : Row) (size : Nat) : Nat → Nat → Nat → Nat → Prop
  | 0,t,r,z => t=8 ∧ r=2^(3*size) ∧ z=0
  | n+1,t,r,z =>
    ∃s q y b d,walk p x size n s q y ∧
      result (2^(3*n)) y (frame x s) (some b) z ∧
      lapse (2^(3*n)) q b (production p (3*n) b) d r ∧ t=s+d+2^(3*n)*28

variable (p : CTS.Program) (w : Word)

def pair : Nat → Nat
  | 0 => 0
  | n+1 => target (3*n) (flow p w n)/2

theorem begins (n : Nat) : 2*pair p w n≤target (3*n) (flow p w n) := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    rw [pair,show 3*(n+1)=3*n+3 by omega]
    have := increasing (3*n) (flow p w n) (flow p w (n+1))
    omega

theorem selected {n s q : Nat} (f : here p w n s q) (c : Option Bool) (z : Nat) :
    result (2^(3*n)) (pair p w n) (frame (seed w) (start (3*n) s)) c z ↔
      c=sample (seed w) s (3*n) ∧ z=pair p w (n+1) :=
  real (begins p w n) (sound p w _ _ _ f).2.1 c z

theorem delay (n s d : Nat) :
    start (3*(n+1)) (s+d)=start (3*n) s+d+2^(3*n)*28 := by
  rw [start,start,show 3*(n+1)=3*n+3 by omega,Nat.pow_add _ (3*n) 3]
  omega

theorem route (n t r z : Nat) :
    walk p (seed w) w.length n t r z ↔
    ∃s,here p w n s r ∧ t=start (3*n) s ∧ z=pair p w n := by
  induction n generalizing t r z with
  | zero =>
    constructor
    · rintro ⟨rfl,rfl,rfl⟩
      exact ⟨4,⟨rfl,rfl⟩,rfl,rfl⟩
    rintro ⟨s,⟨rfl,rfl⟩,rfl,rfl⟩
    exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    constructor
    · rintro ⟨a,q,y,b,d,h,g,k,rfl⟩
      obtain ⟨s,f,rfl,rfl⟩ := (ih a q y).mp h
      obtain ⟨m,e⟩ := (selected p w f _ _).mp g
      exact ⟨s+d,⟨s,q,b,d,f,m.symm,k,rfl⟩,(delay n s d).symm,e⟩
    rintro ⟨v,⟨s,q,b,d,h,g,k,rfl⟩,rfl,rfl⟩
    exact ⟨_,_,_,b,d,(ih _ _ _).mpr ⟨s,h,rfl,rfl⟩,
      (selected p w h _ _).mpr ⟨g.symm,rfl⟩,k,delay n s d⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Pin.Rove
