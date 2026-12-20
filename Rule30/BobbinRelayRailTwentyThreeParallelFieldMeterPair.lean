import Rule30.BobbinRelayRailTwentyThreeParallelFieldMeterRun

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Separation with a fixed controller. The program alternates up and
down forever. One operand encodes m copies of the pair 10 followed
by n copies of 01. All subsequent pairs are 00. On legal examples
the raw zero test after the word distinguishes equality. A finite
summary of the first m pairs cannot answer every such test.
-/

namespace Field.Meter
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

namespace Pair

def silent : Bits := fun _ => false
def clock : Program := fun j => if j%2=0 then .up else .down
def bits (m n : Nat) : Bits := fun j =>
  if j<2*m then j%2==0 else if j<2*(m+n) then j%2==1 else false

def seed (m n : Nat) := tape (bits m n) silent clock false

theorem noCarry (a : Bits) (j : Nat) : carries false a silent j=false := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [carries,ih]
    cases a j <;> rfl

theorem answer (a : Bits) (j : Nat) : out false a silent j=a j := by
  rw [out,noCarry]
  cases a j <;> rfl

theorem level (m n j : Nat) :
    value (bits m n) silent clock false j=min m ((j+1)/2) - min n (j/2-m) := by
  induction j with
  | zero => simp [value]
  | succ j ih =>
    rw [value,ih,answer]
    rcases (by omega : j%2=0 ∨ j%2=1) with t|t <;>
      by_cases l : j<2*m <;> by_cases r : j<2*(m+n) <;>
      simp [clock,bits,t,l,r,update] <;> omega

theorem legal {m n : Nat} (h : n≤m) (j : Nat) :
    Safe (bits m n) silent clock false j := by
  intro k _
  rw [level,answer]
  simp only [bits,clock,Legal]
  (repeat' split) <;> simp <;> omega

theorem same (m n : Nat) :
    drop (seed m n) (16+800*(2*m))=drop (seed 0 n) 16 := by
  rw [seed,seed,Rec.split,(launch _ _ _ _).2,(launch _ _ _ _).2]
  have e (j : Nat) : bits m n (2*m+j)=bits 0 n j := by
    rw [bits,bits,if_neg (by omega : ¬2*m+j<2*m),if_neg (by omega : ¬j<2*0),show (2*m+j)%2=j%2 by omega]
    by_cases h : j<2*n
    · rw [if_pos (by omega),if_pos (by omega)]
    · rw [if_neg (by omega),if_neg (by omega)]
  have d (j : Nat) : clock (2*m+j)=clock j := by
    rw [clock,clock,show (2*m+j)%2=j%2 by omega]
  funext i
  simp only [drop,supply,Nat.zero_add]
  rw [show (800*(2*m)+i)/800=2*m+i/800 by omega,
      show (800*(2*m)+i)%800=i%800 by omega,e,d]
  rfl

theorem stock (m n : Nat) : Repeats (seed m n) (16+800*(2*(m+n))) 1600 := by
  apply period _ _ _ _ _ 2
  · intro j hj
    simp [bits,show ¬j<2*m by omega,show ¬j<2*(m+n) by omega,
      show ¬j+2<2*m by omega,show ¬j+2<2*(m+n) by omega]
  · intro j _;rfl
  intro j _
  simp [clock]

theorem equals {m n : Nat} (h : n≤m) :
    zero (row (seed m n)) (2*(m+n))=true ↔ m=n := by
  rw [seed,test _ _ _ _ _ (legal h _),level,beq_iff_eq]
  omega

theorem unbounded (k : Nat) (remember : Nat → Fin k) (finish : Fin k → Nat → Bool) :
    ¬∀m n,n≤m → finish (remember m) n=zero (row (seed m n)) (2*(m+n)) := by
  intro h
  obtain ⟨m,n,l,_,e⟩ := Cascade.duplicate k (fun i => (remember i).val) (fun i => (remember i).isLt)
  have y := (h m m (Nat.le_refl _)).trans ((equals (Nat.le_refl _)).mpr rfl)
  rw [show remember m=remember n from Fin.ext e,h n m (Nat.le_of_lt l)] at y
  have z := (equals (Nat.le_of_lt l)).mp y
  omega

end Pair
end Field.Meter

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
