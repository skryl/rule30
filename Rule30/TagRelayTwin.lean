import Rule30.TagRelayVetoEffect

/-! Two tail controls distinguish a live quiet queue from a halted
one without losing the phase-four record. Only the register naming
at the second return of each five-turn lap changes. -/
namespace Rule30.TagRelay.Veto.Twin
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open Head (replaceFirst outlet)

def invert (i : Value) : Value := ⟨7-i.val,by omega⟩
def flipLow (i : Value) : Value := [3,2,1,0,7,6,5,4][i.val]!
def answer (u : Bool) (i : Value) := if u then post 3 (flipLow i) else invert (post 2 i)
def testBit (u : Bool) (i : Value) := if u then test 3 (invert i) else test 2 i

def digits (u : Bool) :=
  if u then "0001010020020001121" else "002000102120020001001"
def plan (u : Bool) : Code := List.replicate (9*16) 0 ++ Hub.keys (digits u)

set_option maxHeartbeats 8000000
set_option maxRecDepth 6000

theorem timing (u : Bool) : cost (plan u)=189 := by decide +revert +kernel

theorem action (u : Bool) (i : Value) :
    Holly.apply (plan u) (outlet i)=entry (answer u i) := by
  have h : ∀v : Phase,Holly.apply (List.replicate 9 0) v=v := by decide +kernel
  have w (n : Nat) (v : Phase) : Holly.apply (List.replicate (9*n) 0) v=v := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.mul_succ,←List.replicate_append_replicate,Holly.apply.add,ih,h]
  rw [plan,Holly.apply.add,w]
  decide +revert +kernel

def returnTo (u : Bool) : Head.Return := ⟨answer u,plan u,timing u,action u⟩
def report (u : Bool) := readout (testBit u) (returnTo u)

def cycle (n : Nat) : Gate :=
  if n%5=0 then report false else if n%5=1 then report true else tail n
def encode (n : Nat) (i : Value) : Value := if n%5=1 then invert i else i

theorem write (u : Bool) (i : Value) (v : Bool) :
    answer u (replaceFirst (encode u.toNat i) v)=
      encode (u.toNat+1) (post (if u then 3 else 2) (replaceFirst i v)) := by
  decide +revert +kernel

theorem commute (n : Nat) (i : Value) :
    (cycle n).bit (encode n i)=(tail n).bit i ∧
    (cycle n).control.next (encode n i)=encode (n+1) ((tail n).control.next i) := by
  by_cases h : n%5=0
  · rw [cycle,if_pos h,encode,if_neg (by omega),encode,if_pos (by omega),tail,h]
    exact ⟨rfl,rfl⟩
  by_cases l : n%5=1
  · rw [cycle,if_neg h,if_pos l,encode,if_pos l,encode,if_neg (by omega),tail,l]
    exact (by decide +kernel : ∀j : Value,
      (report true).bit (invert j)=(contact 3).bit j ∧
      (report true).control.next (invert j)=(contact 3).control.next j) i
  rw [cycle,if_neg h,if_neg l,encode,if_neg l,encode,if_neg (by omega)]
  exact ⟨rfl,rfl⟩

def localGate (r s k : Nat) : Gate :=
  if k<done r s then gate r s k else cycle (k-done r s)
def register (r s : Nat) (a b : Bool) (k : Nat) :=
  if k<done r s then reg r s a b k else encode (k-done r s) (reg r s a b k)
def script (r s : Nat) : Radix.Station.Program := fun k => (localGate r s k).control

theorem beforeEnd (r s : Nat) (a b : Bool) {k : Nat} (l : k≤done r s) :
    register r s a b k=reg r s a b k := by
  rw [register]
  split
  · rfl
  rw [Nat.sub_eq_zero_of_le l];rfl

theorem nextGate (r s n : Nat) : localGate r s (done r s+n)=cycle n := by
  rw [localGate,if_neg (by omega),Nat.add_sub_cancel_left]

theorem inLap (r s : Nat) (a b : Bool) (n : Nat) :
    register r s a b (done r s+n)=encode n (cell a b n) := by
  rw [register,if_neg (by omega),Nat.add_sub_cancel_left,reported]

theorem trace (r s : Nat) (a b : Bool) (k : Nat) :
    (localGate r s k).bit (register r s a b k)=
      head (Rotor.Front.Pair.Compass.Siren.after (beginAt r s a b) k) ∧
    (script r s k).next (register r s a b k)=register r s a b (k+1) := by
  have h := Veto.trace r s a b k
  rw [script]
  by_cases l : k<done r s
  · rw [localGate,if_pos l,beforeEnd _ _ _ _ (by omega),beforeEnd _ _ _ _ (by omega)]
    exact h
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
  rw [issued,reported,Nat.add_assoc,reported] at h
  rw [nextGate,inLap,Nat.add_assoc,inLap,(commute _ _).1,(commute _ _).2,h.2]
  exact ⟨h.1,rfl⟩

theorem stateAt (r s : Nat) (a b : Bool) (k : Nat) :
    state (Radix.Station.maps (script r s)) 0 (Head.triple a b true) k=register r s a b k := by
  induction k with
  | zero => rw [beforeEnd _ _ _ _ (Nat.zero_le _),reg,if_pos (Nat.zero_le _)];rfl
  | succ k ih =>
    rw [state,ih,Nat.zero_add]
    exact (trace r s a b k).2

theorem cyclic (r s : Nat) : Radix.Station.Repeats (script r s) (done r s) 5 := by
  refine ⟨by decide,fun k l => ?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [script,script,Nat.add_assoc,nextGate,nextGate,cycle,cycle,tail,tail,Nat.add_mod_right]

end Rule30.TagRelay.Veto.Twin
