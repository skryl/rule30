import Rule30.QuickStopFreeCode

/-! An eleven-tick queue with the fixed site-three oscillator.
At singleton one, the row selects one of 11, 10 and 0.
The source of the selector bits is left open. -/
namespace Rule30.Quick.Stop.Free.Tripwire

inductive Slot where
  | vacant | zero | one | ten | eleven | alarm
  deriving DecidableEq,Repr

def Slot.number : Slot → Nat
  | .vacant => 0
  | .zero => 1
  | .one => 2
  | .ten => 3
  | .eleven => 4
  | .alarm => 5

def Slot.word : Slot → List Bool
  | .zero => [false]
  | .one => [true]
  | .ten => [true,false]
  | .eleven => [true,true]
  | _ => []

abbrev Pins := Nat → Bool
def pins (x : Row) : Pins := fun i => x ↑i
def bits (z : Nat) : Pins := z.testBit

def state (r : Pins) : Slot :=
  if !(r 10 && r 14) then .vacant
  else if r 19 then (if r 21 then .ten else .eleven)
  else if r 16 then .zero else .one

def select (r : Pins) : Slot :=
  if r 24 || r 25 then .zero else if r 21 then .eleven else .ten

def advance (s : Slot) (r : Pins) : Slot :=
  match s with
  | .vacant | .alarm => .alarm
  | .zero => .vacant
  | .one => select r
  | .ten => .zero
  | .eleven => .one

def target (r : Pins) := advance (state r) r

def fits (w z : Nat) : Prop :=
  20≤w ∧ (26≤w ∨ state (bits z)=.vacant ∨ (z.testBit 19=false ∧ z.testBit 16=true))

instance (w z : Nat) : Decidable (fits w z) := by unfold fits;infer_instance

theorem location (x : Row) {i : Nat} (v : i<36) : (low (move x)).testBit i=pins x i := by
  rw [low_bit _ v,move,pins]
  congr 1;omega

theorem exactPins (x : Row) {w z : Nat} (g : fits w z) (e : low (move x)%2^w=z) :
    state (pins x)=state (bits z) ∧ target (pins x)=target (bits z) := by
  have p (i : Nat) (l : i<w) (a : i<36) : pins x i=bits z i := by
    rw [←location x a,bits,←e,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]
  obtain ⟨v,h⟩ := g
  have s : state (pins x)=state (bits z) := by
    unfold state
    rw [p 10 (by omega) (by decide),p 14 (by omega) (by decide),
      p 16 (by omega) (by decide),p 19 (by omega) (by decide)]
    rcases h with a|a|a
    · rw [p 21 (by omega) (by decide)]
    · have q : (!(bits z 10 && bits z 14))=true := by
        unfold state at a
        split at a
        · assumption
        split at a <;> split at a <;> contradiction
      rw [if_pos q,if_pos q]
    have q : bits z 19=false := a.1
    rw [q];rfl
  refine ⟨s,?_⟩
  rw [target,target,s]
  by_cases a : state (bits z)=.one
  · have u : 26≤w := by
      rcases h with b|b|b
      · exact b
      · rw [b] at a;contradiction
      have t : bits z 16=true := b.2
      have q : bits z 19=false := b.1
      simp [state,t,q] at a
      split at a <;> contradiction
    rw [a,advance,advance,select,select,p 24 (by omega) (by decide),
      p 25 (by omega) (by decide),p 21 (by omega) (by decide)]
  cases b : state (bits z) <;> first | rfl | contradiction

theorem exactGate (x : Row) {w z : Nat} (v : 12≤w) (e : low (move x)%2^w=z) :
    hit x=gate z := by
  have g := Nat.mod_mod_of_dvd (low (move x)) (Nat.pow_dvd_pow 2 (show 12≤w from v))
  rw [e] at g
  unfold hit word gate
  congr 1
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
  omega

end Rule30.Quick.Stop.Free.Tripwire
