import Rule30.GridRevisitClockRailParityCrossRear

/-!
The rear profile determines the raw two-cell choice on tick one.
In either case all farther cells are identical. This port issues the
physical parity marker while exposing a shared western continuation.
-/
namespace Rule30.Grid.Revisit.ClockRail.Parity.Cross
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open Guard.Stable (segment)
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
set_option Elab.async false
open Opposed (Joint)

def line (b : Bool) (s : Tape) := Guard.pad (gate b) 145 36 s
def wire (s : Tape) := send cold (line false s)

variable {x s : Tape} {n i j : Nat} {b : Bool}

theorem same (b : Bool) (s : Tape) (i : Nat) (h : 1<i) :
    line b s i=line false s i := by
  unfold line Guard.pad
  rw [Rec.concat,Rec.concat]
  split
  · cases b
    · rfl
    have u : gate true=gate false ^^^ 3 := by decide
    have v : Nat.testBit 3 i=false := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le (by decide : 3<2^2) (Nat.pow_le_pow_right (by decide) h))
    rw [u,Nat.testBit_xor,v,Bool.xor_false]
  rfl

theorem load (b : Bool) (s : Tape) : fill (if b then hot else cold) (wire s)=line b s := by
  cases b
  · exact Repeat.fillSend _ _
  funext i
  match i with
  | 0 => rfl
  | 1 => rfl
  | i+2 =>
    rw [same true _ _ (by omega)]
    exact congrFun (Repeat.fillSend cold (line false s)) (i+2)

theorem past77 (h : Joint (steps x 77) n i j false)
    (w : Window (steps x 77) n 520 extension.testBit) :
    trace (steps x 77) (n+520) 76=incoming ∧
    state (push x) (n+520)=(if j != 0 then hot else cold) := by
  have z := rear h.rear w
  have r : At (steps x 77) (n+520) (incoming++[if j != 0 then hot else cold]) := by
    cases j with
    | zero => exact (At.take (a:=incoming++[cold]) (b:=lastMark.drop 2) z).1
    | succ j =>
      exact (At.take (a:=incoming++[hot])
        (b:=sourceClock.drop 2 ++ train sourceClock lastMark j) z).1
  obtain ⟨p,q⟩ := At.take (a:=incoming) (b:=[if j != 0 then hot else cold]) r
  have e : passes (steps x 77) 76=push x := by
    rw [show (77:Nat)=1+76 by rfl,steps_add,reverse_cancel];rfl
  rw [show incoming.length=76 by rfl,e] at q
  exact ⟨p,(List.cons.inj q).1⟩

theorem port (h : Joint (steps x 77) n i j false)
    (w : Window (steps x 77) n 520 extension.testBit) (d : drop x (n+520)=wire s) :
    drop (steps x 1) (n+520)=line (j != 0) s := by
  have e := Repeat.before x (n+520) 1
  change drop (steps x 1) (n+520)=fill (state (push x) (n+520)) (drop x (n+520)) at e
  rw [e,(past77 h w).2,d,load]

theorem raw (h : Joint (steps x 77) n i j false)
    (w : Window (steps x 77) n 520 extension.testBit) (d : drop x (n+520)=wire s) :
    x (n+519)=(j != 0) ∧ steps x 1 (n+520)=(j != 0) ∧
    steps x 1 (n+521)=(j == 0) := by
  have z := (past77 h w).2
  have p := port h w d
  have m : (state (push x) (n+520)).bit=(j != 0) := by rw [z];cases j <;> rfl
  refine ⟨(congrFun (RingScan.recover x) (n+519)).symm.trans m,?_,?_⟩
  · apply (congrFun p 0).trans
    cases (j != 0) <;> rfl
  apply (congrFun p 1).trans
  rw [show (j == 0)=(!(j != 0)) by change (j == 0)=(!(!(j==0))); rw [Bool.not_not]]
  cases (j != 0) <;> rfl

end Rule30.Grid.Revisit.ClockRail.Parity.Cross
