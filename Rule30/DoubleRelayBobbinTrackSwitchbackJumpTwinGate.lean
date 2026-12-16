import Rule30.DoubleRelayBobbinTrackSwitchbackJumpTwin

/-! Two independently writable source inputs on a fixed periodic
controller. The first instruction choice is proved. The second
result below is stated in terms of the actual live operand. -/
namespace Rule30.TrackChime.Switchback.Fork.Jump
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open Routing.Op (LeftEq)
open Beacon.Long (test)
set_option Elab.async false
set_option maxHeartbeats 1500000
open ForwardLoom.B75.Diagonal (plate cut6 branch6 read6)
open Fir (view)
open Packet (Has)
open HiddenTile.Holly.Home.Sixteen (span)
open Beacon (Blank)
open Beacon.Long (Frame)
open ForwardLoom.B75.Diagonal (cut5 branch5 read5)
variable {x y : Row} {b : Bool} {i : Nibble} {n m : Nat}


namespace Circuit
open Rotor.Front.Pair.Compass Queue.Flare Penta
variable {w : Program} {p a : Bool}


def pair (b c : Bool) := twin (dispatch (· ^^ ·)) 9271 false false b false false c
def localRun (b c s r : Bool) := result (pair b c) 9271 s r

theorem pairPins (b c : Bool) (j : Int) :
    pair b c j = if j=25 then b else if j=9296 then c else pair false false j := by
  rw [pair,pair,twin,twin]
  split
  next h =>
    rw [if_neg (by omega : j≠9296),pins _ _ _ b]
    split
    next h =>
      subst j
      rw [if_neg (by decide),pins,if_pos rfl]
    split
    · rfl
    next l =>
      split
      next h => rw [pins,if_neg (by omega),if_neg l,if_pos h]
      rfl
  next h =>
    rw [if_neg (by omega : j≠25),pins _ _ _ c]
    split
    next p =>
      rw [if_neg (by omega : j≠9296),pins,if_pos p]
    split
    · rw [if_pos (by omega)]
    next p =>
      rw [if_neg (by omega : j≠9296)]
      split
      next l => rw [pins,if_neg (by omega),if_neg p,if_pos l]
      rfl

theorem produced (b c : Bool) :
    run (pair b c) 1312 1329=(!b) ∧ run (pair b c) 1312 10600=(!c) := by
  have u := simultaneous (dispatch (· ^^ ·)) false false b false false c (d:=9271) (by decide)
  have e (v : Bool) : Logic.output false false v=(!v) := by cases v <;> rfl
  rw [pair,show (10600:Int)=9271+1329 by decide,←e b,←e c]
  exact u

theorem pairDelivery (b c s r : Bool) :
    Admit (· ^^ ·) (localRun b c s r) (b ^^ s) := by
  have g : signal false false b=b := by cases b <;> rfl
  have h := receive (d:=9271) (twinWest (dispatch (· ^^ ·)) false false b false false c
    (d:=9271) (by decide)) (by decide) s r
  rw [g] at h
  exact h

theorem route (b c s r d : Bool) :
    let y := localRun b c s r
    let v := b ^^ s
    let f := freshAt y v
    let t := announced true v
    let z := v ^^ f
    First d y t ∧ Next d y t (t+gap v z) ∧
      Open (dispatch (· ^^ ·)) (advance (advance 0 v) z)
        (run y (t+gap v z+lead z)) z := by
  have f := pairDelivery b c s r
  exact ⟨f.2.2.1 d,(f.report d).1,(f.report d).2.1⟩

theorem recognize (b c s r d : Bool) :
    First d (localRun b c s r) (announced true true) ↔
      Halts CTS.next CTS.halted (Logic.initial false false (b ^^ s)) := by
  have a := (pairDelivery b c s r).2.2.1 d
  have g (v : Bool) : Logic.output false false v=(!v) := by cases v <;> rfl
  rw [Logic.halts,g]
  generalize hv : (b ^^ s)=v at a ⊢
  cases v
  · refine iff_of_false ?_ (by decide)
    intro e
    exact e.2 _ (by decide : announced true false<announced true true) a.1
  exact iff_of_true a rfl

set_option exponentiation.threshold 400000 in
theorem finite :
    ∃s p,0<p ∧ s+p≤2^(2*(6872+entry true+45870*3))+219 ∧
      ∀b c,Birch.Exterior (pair b c) s p ∧ ∀i,9300<i → pair b c i=false := by
  obtain ⟨s,p,l,u,f⟩ := Tide.periodic _ _ true Logic.Channel.authorized.slot (period (· ^^ ·))
  refine ⟨s,p,l,u,?_⟩
  intro b c
  constructor
  · intro k
    rw [pair,twin,twin,if_pos (by omega),if_pos (by omega)]
    exact f _ k
  intro i h
  rw [pair,twin,if_neg (by omega),board,show i-9271=8+(i-9279) by omega,
    Tide.literal _ _ _ _ _ _ (by omega),Logic.payload]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (show Logic.raw false false c<2^22 by cases c <;> decide)
    (Nat.pow_le_pow_right (by decide) (by omega)))

end Circuit
end Rule30.TrackChime.Switchback.Fork.Jump
