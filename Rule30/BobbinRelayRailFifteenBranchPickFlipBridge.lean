import Rule30.BobbinRelayRailFifteenBranchPickFlip
import Rule30.BobbinRelayRailFifteenBranchProgram

/-!
Two bridges from the ordinary five-state register to a stored marker
bit. One accepts the actual zero dispatcher. The other accepts the
two possible outcomes of the final OR stage. Neither uses a copy of
the result in its input word.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

def zeroWord := 0x320c7071560fc9b460fd3
def logicWord := 0x6205c6833d693c853cf4

def zeroWordFalse : Plan := [
  (11,digits "0212"),
  (5,digits "20212"),
  (5,digits "020212"),
  (5,digits "0020212"),
  (5,digits "20020212"),
  (5,digits "020020212"),
  (5,digits "2020020212"),
  (5,digits "12020020212"),
  (4,digits "202020200212"),
  (4,digits "2102120200212"),
  (6,digits "20022102210212"),
  (4,digits "221202020200212"),
  (6,digits "2121022102210212"),
  (12,digits "0222102210202002")]

theorem zeroWordFalse_ok :
    verifyFor lastFive (incoming false 0) zeroWordFalse zeroWord (digits "202")=true := by
  decide +kernel

def zeroWordTrue : Plan := [
  (4,digits "0212"),
  (4,digits "00212"),
  (6,digits "221212"),
  (4,digits "1200212"),
  (6,digits "20221212"),
  (4,digits "221200212"),
  (6,digits "2120221212"),
  (4,digits "12221200212"),
  (6,digits "202120221212"),
  (4,digits "0212221200212"),
  (6,digits "21021202020212"),
  (5,digits "210202020020212"),
  (15,digits "0212121212210212"),
  (8,digits "0222102210202000")]

theorem zeroWordTrue_ok :
    verifyFor lastFive (incoming true 0) zeroWordTrue zeroWord (digits "212")=true := by
  decide +kernel

def logicWordFalse : Plan := [
  (6,digits "0212"),
  (6,digits "00212"),
  (4,digits "200212"),
  (6,digits "2210212"),
  (4,digits "20200212"),
  (4,digits "120200212"),
  (5,digits "2120020212"),
  (4,digits "02020200212"),
  (4,digits "102120200212"),
  (8,digits "0000212210212"),
  (4,digits "00002020200212"),
  (5,digits "022102121210212"),
  (9,digits "2221200002021212"),
  (10,digits "0222102210202002")]

theorem logicWordFalse_ok :
    verifyFor lastFive (incoming false 0) logicWordFalse logicWord (digits "212")=true := by
  decide +kernel

def logicWordTrue : Plan := [
  (2,digits "0212"),
  (4,digits "00212"),
  (4,digits "200212"),
  (6,digits "2020212"),
  (5,digits "20020212"),
  (9,digits "120221212"),
  (4,digits "2221200212"),
  (4,digits "12120200212"),
  (5,digits "102121210212"),
  (5,digits "2000221210212"),
  (7,digits "00002121210212"),
  (4,digits "020202020200212"),
  (6,digits "0212212120221212"),
  (14,digits "0222102210202000")]

theorem logicWordTrue_ok :
    verifyFor lastFive (incoming true 0) logicWordTrue logicWord (digits "020")=true := by
  decide +kernel

def bridge (s : Tape) := Rec.concat zeroWord.testBit 82 s
def logic (s : Tape) := Rec.concat logicWord.testBit 79 s
def folded (b : Bool) : State := if b then 1 else 3

variable {x s : Tape} {n : Nat} {b : Bool}

theorem profile {a : State} (h : inlet x n=key a) : At x n (trits (key a)) := by
  change trace x n 3=_
  rw [triple,h]

theorem crossZero (h : Contact.Ready x n (Dispatch.label b) (bridge s)) :
    At x (n+82) (incoming b 0) ∧ drop x (n+82)=s := by
  have w : Window x n 82 zeroWord.testBit :=
    fun j l => (congrFun h.tail j).trans (if_pos l)
  refine ⟨?_,by rw [Rec.split,h.tail,bridge,Rec.tail]⟩
  cases b
  · exact provenFor lastFive_ok (s:=zeroWordFalse) (w:=zeroWord)
      (profile h.active) w zeroWordFalse_ok
  · exact provenFor lastFive_ok (s:=zeroWordTrue) (w:=zeroWord)
      (profile h.active) w zeroWordTrue_ok

theorem crossLogic (h : Contact.Ready x n (folded b) (logic s)) :
    At x (n+79) (incoming b 0) ∧ drop x (n+79)=s := by
  have w : Window x n 79 logicWord.testBit :=
    fun j l => (congrFun h.tail j).trans (if_pos l)
  refine ⟨?_,by rw [Rec.split,h.tail,logic,Rec.tail]⟩
  cases b
  · exact provenFor lastFive_ok (s:=logicWordFalse) (w:=logicWord)
      (profile h.active) w logicWordFalse_ok
  · exact provenFor lastFive_ok (s:=logicWordTrue) (w:=logicWord)
      (profile h.active) w logicWordTrue_ok

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip
