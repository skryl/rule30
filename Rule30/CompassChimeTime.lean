import Rule30.CompassChimeSum

/-!
The first physical address j alone fixes both possible durations
and the opening of the later receiver. The full rank is used here
to prove these formulas, never as a run-time input to the clock.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Chime
open Gray (index)
open Tally (point indexed)
open Turn (branch)

def fast (j : Nat) := 1+32*2^j
def slow (j : Nat) := 1+(130+32*j)*2^j
def middle (j : Nat) := (33+16*j)*2^j
def span (j : Nat) (b : Bool) := if b then slow j else fast j
def duration (n : Nat) := span (index n) (branch n (index n))

theorem order (j : Nat) : 0<fast j ∧ fast j≤middle j ∧ middle j+fast (j+1)<slow j := by
  have p := Nat.two_pow_pos j
  unfold fast middle slow
  rw [Nat.add_mul,Nat.add_mul,Nat.pow_succ,Nat.mul_assoc 32,Nat.mul_assoc 16]
  have : 0≤j*2^j := Nat.zero_le _
  omega

theorem simple {n j : Nat} (h : j=index n) :
    phase (n+1)=phase n+fast j := by
  rw [h,phase,phase,total,fast]
  omega

theorem one (j k : Nat) :
    phase (point j (k+1))=phase (point j k)+
      (1+16*j+32*2^(index k))*2^j := by
  rw [block,block,total,Nat.mul_comm _ (2^j),←Nat.mul_add]
  apply congrArg (fun a => 2^j*a)
  rw [Nat.mul_succ j (k+1)]
  omega

theorem twice {n j : Nat} (h : j=index n) :
    phase (n+2^j)=phase n+middle j := by
  let u := n/2^(j+1)
  have a : n=point j (2*u) := by rw [point,←Turn.starts h,Nat.add_sub_cancel]
  rw [a,←Tally.increment,one,low,middle,show 1+16*j+32*2^0=33+16*j by omega]

theorem later {n j : Nat} (h : j=index n) (b : branch n j=true) :
    phase (n+1+2^(j+1))=phase n+slow j := by
  let u := n/2^(j+1)
  have a : n=point j (2*u) := by rw [point,←Turn.starts h,Nat.add_sub_cancel]
  have v : u%4=0 := of_decide_eq_true b
  have z : index (2*u+1)=1 := by rw [high,show u=2*(u/2) by omega,low]
  let k := point j (2*u+1+1)
  have s : k=n+2^(j+1) := by rw [a,Nat.pow_succ];unfold k;rw [Tally.increment,Tally.increment];omega
  have g : j=index k := by
    apply (Turn.address (k:=u+1) _).1
    rw [show k=point j (2*u+1+1) from rfl,indexed,show 2*(u+1)=2*u+1+1 by omega]
  rw [show n+1+2^(j+1)=k+1 by omega,simple g,show k=point j (2*u+1+1) from rfl,
    one,z,Tally.increment,←a,twice h,fast,middle,slow]
  simp only [Nat.add_mul,Nat.mul_assoc]
  omega

theorem advance (n : Nat) : phase (Turn.step n)=phase n+duration n := by
  unfold Turn.step duration span
  cases b : branch n (index n)
  · rw [if_neg (by decide)];exact simple rfl
  rw [if_pos rfl,show true.toNat=1 from rfl,(Turn.trials ..).2]
  exact later rfl b

end Rule30.Rotor.Front.Pair.Compass.Chime
