import Rule30.BobbinRelayRailTwinStageRaceOpposedExterior

/-!
A shorter record for the same rear zero test. The front is
conditionally cleared. The rear count survives in both cases
with two distinct departure markers and a fixed offset.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Keep
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 100000000
set_option maxRecDepth 8000


def bits : Nat := 0x30b0d7684d7f4b1469afe96586407ab6cf24d845c760
def gate (clear : Bool) := bits ^^^ (3*clear.toNat)
def port (clear : Bool) (s : Tape) := Guard.pad (gate clear) 174 8 s
def stock (s : Tape) := Repeat.unscan (pulse.take 2) (port false s)
def marker (clear : Bool) := if clear then digits "0202221200212" else digits "222120202"
def length8 := train pulse [] 8
def result (i j : Nat) := if j=0 then 0 else i

theorem locked : Steady pulse pulse bits 174 := by apply steady <;> decide +kernel

theorem low :
    examine 172 (gate true) [] (train pulse [] 1).reverse
      (length8.reverse ++ Turn.lead false)=true := by decide +kernel

theorem firstBit (v : Bool) : (gate v).testBit 0=v := by cases v <;> rfl

theorem common (b c : Bool) (s : Tape) (i : Nat) (p : 1<i) :
    port b s i=port c s i := by
  unfold port Guard.pad
  rw [Rec.concat,Rec.concat]
  split
  · have q (b : Bool) : (3*b.toNat).testBit i=false := by
      cases b
      · simp
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 3<2^2)
        (Nat.pow_le_pow_right (by decide) p))
    rw [gate,gate,Nat.testBit_xor,Nat.testBit_xor,q,q]
  rfl

theorem load (s : Tape) (b : Bool) :
    fill (if b then hot else cold) (fill hot (stock s))=port b s := by
  change fill _ (fill hot (send hot (send cold (port false s))))=_
  rw [Repeat.fillSend]
  cases b
  · exact Repeat.fillSend _ _
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [common true false _ _ (by omega)]
      exact congrFun (Repeat.fillSend cold (port false s)) (i+2)

theorem select {x s : Tape} {n i j : Nat} {a : Bool}
    (h : Joint (steps x 2) n i j a) (d : drop x n=stock s) :
    drop (steps x 2) n=port (j==0) s := by
  have q := Repeat.before x n 2
  have e := rear h
  have t : trace (steps x 2) n 2=[if (j==0) then hot else cold,hot] := by
    rw [trace,steps,RingScan.recover,trace]
    change [state (push (push x)) n,state (push x) n]=_
    simp only [e.1,e.2,beq_iff_eq]
  rw [q,t,d]
  exact load s _

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Keep
