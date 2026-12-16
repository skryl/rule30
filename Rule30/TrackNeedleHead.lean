import Rule30.TrackNeedleScan

namespace Rule30.TrackNeedle
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000

def head (p : Nat → Int) (a c : Nat) := decide (p a<p c)
def choice (p : Nat → Int) (a c : Nat) := if head p a c then a else c
def later (p : Nat → Int) (a c : Nat) := min (p a) (p c)

theorem indexed (j : Nat) (v : Word) : index (launch j v)=TrackBeacon.clock.tap j := by
  have g : body v+1=2*(body v/2)+1 := by rw [Queue.twice]
  rw [Queue.formula,g,location]

theorem rise (j : Nat) (v : Word) :
    index (launch j (true::v)+3*2^j)=TrackBeacon.clock.tap (j+1) := by
  have g : launch j (true::v)+3*2^j=2^(j+1)*(2*(2+2*body v)+1) := by
    rw [Queue.formula,Queue.body,Bool.toNat_true,Nat.pow_succ,
      Nat.mul_assoc (2^j),Nat.mul_comm 3 (2^j),←Nat.mul_add]
    congr 1;omega
  rw [g,location]

theorem fall (j : Nat) (v : Word) :
    index (launch j (false::v)+2^j)=TrackBeacon.clock.tap (j+1) := by
  rw [Queue.pause,location]

theorem short (j : Nat) (v : Word) : launch j (true::v)+2^j=launch (j+3) v :=
  Queue.pop j true v
theorem long (j : Nat) (v : Word) : launch j (false::v)+3*2^j=launch (j+3) v := by
  have a := Queue.pop j false v
  rw [Queue.skip,if_neg (by decide),Nat.pow_succ] at a
  omega

variable {u : Word} {t j : Nat} {b : Bool} {v : Word}

theorem measured (e : epoch u+t=launch j (b::v)) :
    let p := reading u
    let a := t+2^j
    let c := t+3*2^j
    head p a c=b ∧ later p a c=front u (j+3) ∧
      epoch u+choice p a c=launch (j+3) v := by
  have h := TrackBeacon.clock.decreasing (show j+1<j+3 by omega)
  dsimp only
  unfold choice head later front reading
  rw [←Nat.add_assoc,←Nat.add_assoc,e]
  cases b
  · rw [fall,long,indexed,decide_eq_false (by omega),Int.min_eq_right (by omega),
      if_neg (by decide),←Nat.add_assoc,e,long]
    exact ⟨rfl,rfl,rfl⟩
  rw [rise,short,indexed,decide_eq_true (by omega),Int.min_eq_left (by omega),
    if_pos rfl,←Nat.add_assoc,e,short]
  exact ⟨rfl,rfl,rfl⟩

end Rule30.TrackNeedle
