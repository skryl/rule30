import Rule30.CompassRenew
import Rule30.CompassHue

/-!
One altered cell stays detectable on a slower trajectory forever.
The two fixed half-lines are copies of one period-101 row with
a phase difference of 14. The only input cell is site 202.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Phase
open Ruler
open Port.Wake.Write (sameCone)

def base : Row := fun j => if j<200 then stock 0 j else stock 0 (j-14)
def input (b : Bool) : Row := fun j => if j=202 then b else base j

def sample (b : Bool) (k : Nat) := run (input b) (10*k+4) (202+k)
def bound (b : Bool) := if b then 10 else 2

theorem one : input true=base := by
  funext j
  rw [input]
  split
  · subst j;decide
  rfl

theorem pair (j : Int) : input false j≠input true j ↔ j=202 := by
  rw [input,input]
  split <;> simp_all

theorem front (b : Bool) : Lane .right (input b) 0 197 := by
  have m (i : Fin 5) (b : Bool) :
      input b (197+i.val)=(17:Nat).testBit i.val := by decide +revert +kernel
  refine ⟨by unfold Aligned;decide,
      ⟨fun i hi => m ⟨i,hi⟩ b,0,by decide,fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩,?_⟩
  intro j lo
  rw [input,if_neg (by omega),base,if_pos (by omega),Bool.false_and,Bool.xor_false]

private theorem plain (k : Nat) (j d : Int)
    (h : ∀ i, j≤i → i≤j+2*k → base i=stock 0 (i-d)) :
    frame base k j=stock k (j-d) := by
  induction k generalizing j with
  | zero => rw [origin,h _ (by omega) (by omega)]
  | succ k ih =>
    rw [add,tick,stock.next,ih _ (fun i lo hi => h i (by omega) (by omega)),
      ih (j+1) (fun i lo hi => h i (by omega) (by omega)),
      ih (j+2) (fun i lo hi => h i (by omega) (by omega)),
      show j+1-d=j-d+1 by omega,show j+2-d=j-d+2 by omega]

private theorem center (i : Fin 20) :
    frame base 10 (180+i.val)=input false (189+i.val) := by
  have a : Fits base 180 40 398708659085 := by
    have v : ∀ j : Fin 40, base (180+j.val)=(398708659085:Nat).testBit j.val := by decide +kernel
    intro j hj
    exact v ⟨j,hj⟩
  have q : ∀ j : Fin 20,
      (evolve 398708659085 10).testBit j.val=input false (189+j.val) := by decide +kernel
  exact (sameCone a (by omega)).trans (q i)

theorem shift_step : shift (run (input true) 10) 1=input false := by
  funext j
  rw [one,shift,show run base 10 (j+1)=frame base 10 (j-9) by
    rw [frame,show j-9+↑(10:Nat)=j+1 by omega]]
  by_cases lo : j<189
  · rw [plain 10 (j-9) 0 (by intro i a b;rw [base,if_pos (by omega),Int.sub_zero]),
      input,if_neg (by omega),base,if_pos (by omega),stock,stock]
    apply bit.same
    omega
  by_cases hi : 209≤j
  · rw [plain 10 (j-9) 14 (by intro i a b;rw [base,if_neg (by omega)]),
      input,if_neg (by omega),base,if_neg (by omega),stock,stock]
    apply bit.same
    omega
  have h := center ⟨(j-189).toNat,by omega⟩
  simpa only [show (180:Int)+↑(j-189).toNat=j-9 by omega,
    show (189:Int)+↑(j-189).toNat=j by omega] using h

theorem next (k : Nat) : sample false k=sample true (k+1) := by
  rw [sample,sample,←shift_step,Port.Wake.displaced,←run_add,
    show 10+(10*k+4)=10*(k+1)+4 by omega,show (202:Int)+k+1=202+↑(k+1:Nat) by omega]

theorem values (b z : Bool) (m : Nat) :
    ∃ k, m≤k ∧ k≤m+bound z ∧ sample b k=z := by
  have a := (Lane.right (front b) m).1
  have e : ∃ i≤bound z, Cases.read (frame (input b) (10*m)) (197-9*m) i=z := by
    cases z
    · exact Cases.off a
    exact Cases.on a
  obtain ⟨i,hi,v⟩ := e
  rw [Cases.shifted] at v
  have f := (Cases.color_at (front b) (m+i)).1
  rw [show (197:Int)+↑(m+i:Nat)+5=202+↑(m+i:Nat) by omega,v] at f
  exact ⟨m+i,by omega,by omega,f⟩

private theorem change (z : Bool) (m r : Nat) (le : m≤r)
    (a : sample true m=z) (b : sample true r=(!z)) :
    ∃ k, m≤k ∧ k<r ∧ sample true k=z ∧ sample false k=(!z) := by
  induction r with
  | zero =>
    rw [show m=0 by omega,b] at a
    cases z <;> contradiction
  | succ r ih =>
    have ne : m≠r+1 := by
      intro e
      rw [e,b] at a
      cases z <;> contradiction
    by_cases q : sample true r=z
    · exact ⟨r,by omega,by omega,q,by rw [next,b]⟩
    obtain ⟨k,lo,hi,h⟩ := ih (by omega) (by cases z <;> cases f : sample true r <;> simp_all)
    exact ⟨k,lo,by omega,h⟩

theorem sensitive (m : Nat) :
    ∃ k, m≤k ∧ k<m+10 ∧ sample false k≠sample true k := by
  let z := sample true m
  obtain ⟨r,lo,hi,b⟩ := values true (!z) m
  obtain ⟨k,h,u,v,e⟩ := change z m r lo rfl b
  have le : bound (!z)≤10 := by cases z <;> decide
  exact ⟨k,h,by omega,by rw [v,e];cases z <;> decide⟩

theorem polarity (z : Bool) (m : Nat) :
    ∃ k, m≤k ∧ k<m+12 ∧ sample true k=z ∧ sample false k=(!z) := by
  obtain ⟨i,a,e,h⟩ := values true z m
  obtain ⟨r,b,f,u⟩ := values true (!z) i
  obtain ⟨k,c,g,p⟩ := change z i r b h u
  have eq : bound z+bound (!z)=12 := by cases z <;> decide
  exact ⟨k,by omega,by omega,p⟩

end Rule30.Rotor.Front.Pair.Compass.Phase
