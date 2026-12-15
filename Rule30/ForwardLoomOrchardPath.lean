import Rule30.ForwardLoomOrchardTable

/-! The 011 prefix enters a two-sweep orbit immediately after a
three-sweep prelude. The 101 prefix enters a pair of sweeps that
divides the token count by three. -/
namespace Rule30.ForwardLoom.Orchard
open Beacon.Source (State cfg atStep add)

def low (n : Nat) := segment 0 "011" "011011110" n
def high (n : Nat) := segment 0 "101" "011011110" n
def even (n : Nat) := segment 2 "01" "101" n
def odd (n : Nat) := segment 1 "1" "011" n
def core (n : Nat) := segment 1 "" "010010101011" n

theorem start (n : Nat) : rounds (low n) 3=even n := by
  change sweep (sweep (sweep (low n)))=_
  rw [low,live0,live1,live2];rfl

theorem cycle (n i : Nat) :
    rounds (low n) (3+2*i)=even n ∧ rounds (low n) (3+2*i+1)=odd n := by
  have a : rounds (low n) (3+2*i)=even n := by
    induction i with
    | zero => exact start n
    | succ i ih =>
      rw [show 3+2*(i+1)=3+2*i+1+1 by omega,advance,advance,ih,even,live3,live4]
  exact ⟨a,by rw [advance,a];exact live3 n⟩

theorem forever (n : Nat) : ¬Halts CTS.next CTS.halted (low n) := by
  rw [exhausted]
  rintro ⟨m,h⟩
  have g : ¬CTS.halted (rounds (low n) (3+2*m)) := by
    rw [(cycle n m).1]
    change ¬(false::true::copies (bits "101") n)=[]
    simp
  exact previous g (by omega : m≤3+2*m) h

theorem stepNext {s r : State} (n : Nat) (e : sweep s=r) :
    rounds s (n+1)=rounds r n := by rw [←e];rfl

theorem reduce (n : Nat) : rounds (high (27*n)) 9=core n := by
  rw [high,stepNext 8 (drain0 _),stepNext 7 (drain1 _),show 27*n=3*(9*n) by omega,
    stepNext 6 (drain2 _),stepNext 5 (drain3 _),stepNext 4 (drain4 _),
    show 9*n=3*(3*n) by omega,stepNext 3 (drain5 _),stepNext 2 (drain6 _),
    stepNext 1 (drain7 _),stepNext 0 (drain8 _)]
  rfl

theorem divideCount (n : Nat) : rounds (core (3*n)) 2=core n := by
  change sweep (sweep (core _))=_
  rw [core,drain9,drain10];rfl

theorem contract (d n : Nat) : rounds (core (n*3^d)) (2*d)=core n := by
  induction d with
  | zero => simp [rounds,iterateSource]
  | succ d ih =>
    rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_comm _ 3,
      show 2*(d+1)=2+2*d by omega,pause,divideCount,ih]

def repeats (d : Nat) := 54*3^d

theorem terminal (d : Nat) : rounds (high (repeats d)) (9+2*d)=core 2 := by
  rw [pause,repeats,show 54*3^d=27*(2*3^d) by omega,reduce,contract]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem endRow : (rounds (core 2) 7).tape=[false] ∧ (rounds (core 2) 8).tape=[] := by
  decide +kernel

theorem lastRound (d : Nat) :
    CTS.halted (rounds (high (repeats d)) (17+2*d)) ∧
    ∀j<17+2*d,¬CTS.halted (rounds (high (repeats d)) j) := by
  have a : ¬CTS.halted (rounds (high (repeats d)) (9+2*d+7)) := by
    rw [pause,terminal,CTS.halted,endRow.1]
    simp
  refine ⟨?_,fun i l => previous a (by omega)⟩
  rw [show 17+2*d=9+2*d+8 by omega,pause,terminal]
  exact endRow.2

end Rule30.ForwardLoom.Orchard
