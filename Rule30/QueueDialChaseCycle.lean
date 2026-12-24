import Rule30.QueueDialChaseEcho

/-! The probe keeps its last pair through all writes. Even the farther
of the two possible taps lies strictly east of the next search target. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Chase
open Pulse (Word)
open Ruler (frame)
open Gong (release)
local notation "flow" => HiddenTile.Ivy.Fifo.line
local notation "unitClock" => Portico.unit
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 500000

def move (h r z : Nat) (x : Row) (rule : Word) (t h' r' next : Nat) :=
  h≠r ∧ ∃b u d,read h z x b next ∧ Gauge.laps h (if b then 8 else 10) u ∧
    Gauge.push r (if b then rule else []) d r' ∧ t=u+d ∧ h'=Gauge.grow h

variable (p : CTS.Program) (w : Word)

/-- This sequence specifies the boundary positions in the invariant.
The reader discovers the positions by motion alone. -/
def base : Nat → Nat
  | 0 => 0
  | n+1 => depth p w (rank (Gauge.rank p w n) ((flow p w n).headD false))/2

theorem safe (n : Nat) (b : Bool) :
    2*base p w n≤depth p w (rank (Gauge.rank p w n) b) := by
  cases n with
  | zero => simp [base]
  | succ n =>
    let a := (flow p w n).headD false
    have l : rank (Gauge.rank p w n) a < rank (Gauge.rank p w (n+1)) b := by
      unfold rank Gauge.rank
      split <;> split <;> omega
    have e : Bearing.level p w≤rank (Gauge.rank p w n) a := by
      unfold rank Gauge.rank;split <;> omega
    have r := increasing p w l e
    change 2*(depth p w (rank (Gauge.rank p w n) a)/2)≤_
    omega

theorem listen (n : Nat) (b : Bool) (v : Word) (e : flow p w n=b::v)
    (c : Bool) (next : Nat) :
    read (Gauge.front p w n) (base p w n)
      (frame (Gauge.root p w) (Gauge.age p w n)) c next ↔
        c=b ∧ next=base p w (n+1) := by
  have g : w≠[] := Gauge.prior p w n (by rw [e];simp) 0 (Nat.zero_le _)
  let j := Cursor.initial p w+3*n
  have u := Cursor.starts p w
  have r : Gauge.rank p w n=j+1 := by unfold j Gauge.rank;omega
  have l : Bearing.level p w≤j+1 := by unfold j;omega
  have z := safe p w n b
  rw [r] at z
  rw [Gauge.member,Gauge.age,Gauge.front,base,r,e]
  rw [measured (four p w j l b v) z (inside p w j l g b),eight p w j l b v]
  rfl

theorem sameMove (n : Nat) (live : flow p w n≠[]) (rule : Word) (t h r next : Nat) :
    let a := Gauge.front p w n
    let b := Gauge.rear p w n
    let x := frame (Gauge.root p w) (Gauge.age p w n)
    move a b (base p w n) x rule t h r next ↔
      Gauge.move a b x rule t h r ∧ next=base p w (n+1) := by
  intro a b x
  obtain ⟨c,v,y⟩ : ∃c v,flow p w n=c::v := by
    cases e : flow p w n with
    | nil => contradiction
    | cons c v => exact ⟨c,v,rfl⟩
  have len (d : Bool) : (if d then 8 else 10:Nat)=10-2*d.toNat := by cases d <;> rfl
  have same (d : Bool) : read a (base p w n) x d next ↔
      Gauge.read a x d ∧ next=base p w (n+1) := by
    rw [show Gauge.read a x d ↔ d=c from Gauge.listen p w n c v y d]
    exact listen p w n c v y d next
  simp only [move,Gauge.move,Gauge.chosen,Gauge.measured,len,same]
  constructor
  · rintro ⟨u,d,k,f,⟨w,l⟩,q,r,s,z⟩
    exact ⟨⟨u,d,k,f,⟨w,q⟩,r,s,z⟩,l⟩
  rintro ⟨⟨u,d,k,f,⟨w,q⟩,r,s,z⟩,l⟩
  exact ⟨u,d,k,f,⟨w,l⟩,q,r,s,z⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Chase
