import Rule30.BobbinRelayRailTwinStageRaceOpposedKeepGrid

/-!
One 268-ray record. The normal mode adds twelve periods in front
and two behind, restoring the same rear marker. A single first-bit
change clears the front and leaves the same continuation available.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Drain
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 100000000
set_option maxRecDepth 8000


def bits : Nat := 0xc2c35da135b4b00ef13d5b6797bb7dc3bf8545c7422412633bf1feb87cbddbee1df
def gate (v : Bool) := bits ^^^ (!v).toNat
def port (v : Bool) (s : Tape) := Guard.pad (gate v) 268 12 s
def stock (s : Tape) := Repeat.unscan (pulse.take 2) (port true s)
def endMark := digits "222102210"
def length12 := train pulse [] 12
def base := Stage.periodic 268 bits.testBit

theorem locked : Steady pulse pulse bits 268 := by apply steady <;> decide +kernel

theorem clear :
    examine 266 (gate false) [] (train pulse [] 1).reverse
      (length12.reverse ++ Turn.lead false)=true := by decide +kernel

theorem firstBit (v : Bool) : (gate v).testBit 0=v := by cases v <;> rfl

theorem common (b c : Bool) (s : Tape) (i : Nat) (p : 0<i) :
    port b s i=port c s i := by
  unfold port Guard.pad
  rw [Rec.concat,Rec.concat]
  split
  · have q (b : Bool) : (!b).toNat.testBit i=false := by
      cases b
      · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1<2^1)
          (Nat.pow_le_pow_right (by decide) p))
      simp
    rw [gate,gate,Nat.testBit_xor,Nat.testBit_xor,q,q]
  rfl


theorem load (s : Tape) (b : Bool) :
    fill (if b then cold else hot) (fill hot (stock s))=port b s := by
  change fill _ (fill hot (send hot (send cold (port true s))))=_
  rw [Repeat.fillSend]
  cases b
  · funext i
    cases i with
    | zero => rfl
    | succ i =>
      rw [common false true _ _ (by omega)]
      have e := congrFun (Repeat.fillSend cold (port true s)) (i+1)
      exact Eq.trans (by cases i <;> rfl) e
  exact Repeat.fillSend _ _

theorem select {x s : Tape} {n i j : Nat} {a : Bool}
    (h : Joint (steps x 2) n i j a) (d : drop x n=stock s) :
    drop (steps x 2) n=port (j != 0) s := by
  have q := Repeat.before x n 2
  have e := rear h
  have t : trace (steps x 2) n 2=[if (j != 0) then cold else hot,hot] := by
    rw [trace,steps,RingScan.recover,trace]
    change [state (push (push x)) n,state (push x) n]=_
    rw [e.1,e.2]
    cases j <;> simp
  rw [q,t,d]
  exact load s _

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Drain
