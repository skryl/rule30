import Rule30.ComplexityGap

/-! Six ticks encode one independent toggle or hold. After the
last toggle request the three-tick spacing continues indefinitely.
The time inside a packet discloses the current instruction as well
as the running sum. -/
namespace Rule30.Complexity.Gap

set_option Elab.async false
set_option maxHeartbeats 2600000

def digit (w : List Bool) (k : Nat) := w[k]?.getD false
def chunk (b : Bool) (i : Nat) := if b then i%2==0 else i%3==0
def train (w : List Bool) (t : Nat) := chunk (digit w (t/6)) (t%6)

theorem atTick (w : List Bool) (k j : Nat) (l : j<6) :
    train w (6*k+j)=chunk (digit w k) j := by
  rw [train,show (6*k+j)/6=k by omega,show (6*k+j)%6=j by omega]

private def across (a b : Bool) (j : Nat) :=
  if j<6 then chunk a j else chunk b (j-6)
private theorem safe (a b : Bool) (j : Fin 6) :
    ok (across a b j.val) (across a b (j.val+1)) (across a b (j.val+2))=true := by
  decide +revert +kernel

theorem legal (w : List Bool) : Legal (train w) := by
  intro t
  let k := t/6
  let r := t%6
  have e (j : Nat) (l : j<8) :
      train w (6*k+j)=across (digit w k) (digit w (k+1)) j := by
    unfold across
    split
    · exact atTick w k j (by omega)
    rw [show 6*k+j=6*(k+1)+(j-6) by omega,atTick w (k+1) _ (by omega)]
  have h := safe (digit w k) (digit w (k+1)) ⟨r,by unfold r;omega⟩
  dsimp only at h
  rw [←e r (by unfold r; omega),←e (r+1) (by unfold r; omega),
      ←e (r+2) (by unfold r; omega),←Nat.add_assoc,←Nat.add_assoc,
      show 6*k+r=t by unfold k r;omega] at h
  exact h

theorem issued (w : List Bool) (k : Nat) :
    train w (6*k+2)=digit w k ∧ train w (6*k+3)= !digit w k := by
  rw [atTick _ _ _ (by decide),atTick _ _ _ (by decide)]
  cases digit w k <;> decide

theorem idle (w : List Bool) (t : Nat) (h : 6*w.length≤t) :
    train w t=(t%3==0) := by
  rw [train,digit,List.getElem?_eq_none (show w.length≤t/6 by omega)]
  change (t%6%3==0)=_
  rw [show t%6%3=t%3 by omega]

theorem packet (w : List Bool) (u : Bool) (k : Nat) :
    total (train w) u (6*(k+1))=(total (train w) u (6*k) ^^ digit w k) := by
  have e := atTick w k 0 (by decide)
  rw [Nat.add_zero] at e
  rw [Nat.mul_succ,total,total,total,total,total,total,e,
      atTick _ _ 1 (by decide),atTick _ _ 2 (by decide),atTick _ _ 3 (by decide),
      atTick _ _ 4 (by decide),atTick _ _ 5 (by decide)]
  cases digit w k <;> cases total (train w) u (6*k) <;> rfl

def parity (w : List Bool) (u : Bool) (k : Nat) :=
  (w.take k).foldl (· ^^ ·) u

theorem step (w : List Bool) (u : Bool) (k : Nat) :
    parity w u (k+1)=(parity w u k ^^ digit w k) := by
  unfold parity digit
  rw [List.take_add_one,List.foldl_append]
  cases w[k]? <;> simp

theorem count (w : List Bool) (u : Bool) (k : Nat) :
    total (train w) u (6*k)=parity w u k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [packet,ih,step]

end Rule30.Complexity.Gap
