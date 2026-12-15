import Rule30.CompassQueueFlareSpanRead

/-! A common scheduled receiver can also distinguish the
ordinary arrival from the delayed one. Its preparation uses
one deadline for both inputs and for the head intervention. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Span.Feed
open ForwardLoom.Feed (Ready state)
open Late (Source check finalWord after nextWord agrees)

private def chunk (r : Nat) : Nat → Nat → Option Nat
  | 0,y => some y
  | t+1,y => if agrees (r+t+1) y then chunk r t (nextWord (r+t+1) y) else none
private def quick (f : Nat → Bool) (r : Nat) : Nat → Nat → Bool
  | 0,y => check f r y
  | j+1,y => match chunk r 11 y with
    | none => false
    | some v => quick f r j v

private theorem piece {y r t z : Nat} (f : Nat → Bool) (n : Nat)
    (h : chunk r t y=some z) :
    check f (11*n+r+t) y=check f (11*n+r) z := by
  induction t generalizing y with
  | zero =>
    rw [chunk,Option.some.injEq] at h
    rw [Nat.add_zero,h]
  | succ t ih =>
    have a : agrees (11*n+r+t+1) y=agrees (r+t+1) y := by
      rw [agrees,agrees,Flare.same (i:=Late.phase (11*n+r+t+1))
        (j:=Late.phase (r+t+1)) (by unfold Late.phase;omega)]
    have b : nextWord (11*n+r+t+1) y=nextWord (r+t+1) y := by
      rw [nextWord,nextWord,Flare.same (i:=Late.phase (11*n+r+t+1)-1)
        (j:=Late.phase (r+t+1)-1) (by unfold Late.phase;omega)]
    rw [chunk] at h
    split at h
    · rename_i e
      rw [←Nat.add_assoc,check,a,b,e,Bool.true_and,ih h]
    cases h

private theorem checked {y r j : Nat} {f : Nat → Bool}
    (h : quick f r j y=true) : check f (11*j+r) y=true := by
  induction j generalizing y with
  | zero => rw [Nat.mul_zero,Nat.zero_add];exact h
  | succ j ih =>
    rw [quick] at h
    cases g : chunk r 11 y with
    | none => rw [g] at h;contradiction
    | some z =>
      rw [g] at h
      rw [show 11*(j+1)+r=11*j+r+11 by omega,piece f j g]
      exact ih h



def packet (b : Bool) := fuel b*2^27+0x1cdcca4
def seed (b : Bool) : Row := fun i =>
  if i<8 then bit (Late.phase 7633+(i-8)) else (packet b).testBit (i-8).toNat

def changed := Copy.flip (run (seed true) 786) 831

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem send : check (finalWord true) 7633 (packet true)=true :=
  checked (r:=10) (j:=693) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem quiet : check (finalWord false) 7633 (packet false)=true :=
  checked (r:=10) (j:=693) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem suppress : check (finalWord false) 6847
    (after 7633 786 (packet true) ^^^ 2^823)=true :=
  checked (r:=5) (j:=622) (by decide +kernel)

variable (b : Bool)

theorem source : Source (seed b) 7633 (packet b) := by
  constructor
  · intro i l;rw [seed,if_pos l]
  intro i
  rw [seed,if_neg (by omega),show (8+↑i-8:Int).toNat=i by omega]

theorem ready : Ready (seed b) 7633 (state b) := by
  apply (source b).ready
  cases b
  · exact quiet
  exact send

theorem erased : Ready changed 6847 (state false) := by
  have h := (source true).advance send (by decide : 786≤7633)
  exact (h.flip 823).ready false suppress

theorem single : Copy.flip (seed false) 56=seed true := by
  funext i
  rw [Copy.flip,seed,seed,show packet true=packet false ^^^ 2^48 by decide,
    Nat.testBit_xor,Nat.testBit_two_pow]
  split
  · split <;> first | omega | rw [decide_eq_true (by omega),Bool.xor_true]
  split
  · rfl
  rw [decide_eq_false (by omega),Bool.xor_false]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Span.Feed
