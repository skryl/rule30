import Rule30.RingTime

/-! Two regular blocks on ever wider prefixes of a single initial
high. Ray i is physical site t−i. The width parameter chooses dates
only. It never occurs in the initial state or the evolution. -/
namespace Rule30.TrackSpool
open RingScan
set_option Elab.async false

def X : Tape := fun i => decide (i%6<3)
def Y : Tape := fun i => decide (i%6=0)
def rays (y : Bool) := if y then Y else X

theorem copy : push Y=X := by
  funext i
  match i with
  | 0 => rfl
  | 1 => rfl
  | i+2 =>
    simp only [push,Y,X,show (i+2)%6=(i%6+2)%6 by omega,
      show (i+1)%6=(i%6+1)%6 by omega]
    generalize h : i%6=r
    have : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
    rcases this with a|a|a|a|a|a <;> rw [a] <;> decide

theorem round : scan X=Y := by rw [←copy,recover]

private theorem sixfold (n : Nat) : Repeats (steps Y n) (2*n) 6 := by
  induction n with
  | zero =>
    intro i _
    unfold Y
    change decide ((i+6)%6=0)=decide (i%6=0)
    rw [Nat.add_mod_right]
  | succ n ih => rw [Nat.mul_succ,steps];exact ih.push

private theorem small : ∀ i : Fin 22,steps Y 8 i.val=spike i.val := by decide +kernel

theorem collapse : steps Y 8=spike := by
  funext i
  by_cases h : i<16
  · exact small ⟨i,by omega⟩
  let k := (i-16)%6+16
  have z : 16≤k ∧ k<22 := by unfold k;omega
  have p : k+6*((i-16)/6)=i := by unfold k;omega
  have a := (sixfold 8).multiple ((i-16)/6) k z.1
  rw [p] at a
  rw [a,show steps Y 8 k=spike k from small ⟨k,z.2⟩]
  simp [spike,show k≠0 by omega,show i≠0 by omega]

theorem base (y : Bool) : passes spike (if y then 8 else 7)=rays y := by
  rw [←collapse]
  cases y
  · have r : steps Y 8=steps X 7 := by
      rw [show 8=1+7 by decide,steps_add,show steps Y 1=X from copy]
    rw [r]
    exact reverse_cancel _ _
  exact reverse_cancel _ _

def start (n : Nat) := 216*n
def xDate (n : Nat) := date (start n) 7
def yDate (n : Nat) := date (start (n*2)) 8
def tick (n : Nat) (y : Bool) := if y then yDate n else xDate n
def view (n : Nat) (y : Bool) := atTime spike (tick n y)

theorem later {n : Nat} (hn : 0<n) : xDate n<yDate n :=
  (wait spike (start n) (start (n*2)) 7 0 (by unfold start;omega)
    (by unfold start;omega) (by unfold start;omega)).1

theorem next {n : Nat} (hn : 0<n) : xDate (n*2)=yDate n+1 := by
  have a := Nat.lt_two_pow_self (n:=start (n*2))
  have : 8≤start (n*2) := by unfold start;omega
  unfold xDate yDate date
  omega

theorem measured {n i : Nat} (hn : 0<n) (y : Bool) (hi : i<start n) :
    view n y i = rays y i := by
  have a : 8≤start n := by unfold start;omega
  rw [view,←base]
  cases y
  · exact observe _ _ _ _ (by omega : 7≤start n) hi
  exact observe _ _ _ _ (show 8≤start (n*2) by unfold start at *;omega)
    (by unfold start at *;omega)

theorem raw (n i : Nat) (y : Bool) :
    view n y i=run (row spike) (tick n y) (↑(tick n y)-(i:Int)) := by
  simp only [view,atTime,Cascade.frame,Int.zero_add]

end Rule30.TrackSpool
