import Rule30.TrackSpoolSpindlePortalShadeLatch

/-!
An unbounded pulse count generates both bits of the saturated
four-way class on neighboring rays. With up to three incoming marks
these are the complemented low sum and the actual binary carry.
The western continuation is preserved on the same orbit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade
namespace Latch
variable {x s : Tape} {n i j k t l w d r : Nat} {a b : Bool} {v : Trace}

structure State where
  lo : Bool
  hi : Bool
  deriving DecidableEq

def State.val (q : State) := q.lo.toNat+2*q.hi.toNat
def classify : Nat → State
  | 0 => ⟨false,false⟩
  | 1 => ⟨true,false⟩
  | 2 => ⟨false,true⟩
  | _+3 => ⟨true,true⟩

theorem value (i : Nat) : (classify i).val=min i 3 := by
  match i with
  | 0 | 1 | 2 => rfl
  | i+3 => rw [Nat.min_eq_right (by omega)];rfl

def prefixIn : State → Trace
  | ⟨false,false⟩ => mark false
  | ⟨true,false⟩ => clock++mark true
  | ⟨false,true⟩ => clock++clock++mark false
  | ⟨true,true⟩ => clock++clock++clock

def tag : State → Trace
  | ⟨false,false⟩ => digits "12121"
  | ⟨true,false⟩ => digits "02021"
  | ⟨false,true⟩ => digits "2020212"
  | ⟨true,true⟩ => digits "212120"

def sumWord := 0xa5efecd9b944feaeb2a8be
def sumTrace := digits "020202122002122202121212002020200121212121212120021221202001212020202020012200212"
def sumLoad (s : Tape) := plate sumWord 90 sumTrace s
def State.pair (q : State) := (!q.lo).toNat+2*q.hi.toNat

theorem sumCheck (q : State) :
    examine 88 sumWord [] (prefixIn q) (sumTrace++tag q)=true ∧
    read (survey 88 sumWord (prefixIn q) 81) 88 2 q.pair=true := by
  rcases q with ⟨a,b⟩
  cases a <;> cases b <;> decide +kernel

theorem input (h : Future x n (signal i (phase false i))) :
    Future x n (prefixIn (classify i)) := by
  match i with
  | 0 | 1 | 2 => exact h
  | i+3 =>
    have p : Future x n (many clock (i+3)++mark (phase false (i+3))) := h
    rw [more,more,more,List.append_assoc,List.append_assoc,List.append_assoc,
      ←List.append_assoc clock clock,←List.append_assoc (clock++clock) clock] at p
    exact (taken p rfl).1

variable {q : State}

theorem contact (l : 2≤n) (h : Future x n (prefixIn q))
    (d : drop x n=sumLoad s) :
    steps x 81 (n+88)=(!q.lo) ∧ steps x 81 (n+89)=q.hi ∧
    Future (steps x 81) (n+90) (tag q) ∧ drop (steps x 81) (n+90)=s := by
  obtain ⟨w,t⟩ := Stage.unpack d
  have e : examine 88 sumWord (trace x n 4) (prefixIn q) (sumTrace++tag q)=true := by
    rw [←(sumCheck q).1]
    rcases q with ⟨a,b⟩
    cases a <;> cases b <;> rfl
  have g := examine_ok (l:=88) l w rfl h e
  obtain ⟨p,z⟩ := taken g (show sumTrace.length=81 by rfl)
  have y := see l w h (sumCheck q).2 (by decide)
  have a : trace (steps x 81) (n+90) 81=sumTrace.reverse := p
  refine ⟨(y 0 (by decide)).trans ?_,(y 1 (by decide)).trans ?_,z,
    by rw [Repeat.before,a,t,Repeat.packed]⟩ <;>
    rcases q with ⟨a,b⟩ <;> cases a <;> cases b <;> rfl

end Latch
end Shade

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
