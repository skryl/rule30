import Rule30.TransitFrontCheck
import Rule30.Center
import Rule30.Ruler

/-!
Every pair of adjacent rays sufficiently far to the left of a finite
start displays all four input pairs. In fact they do so during an
eight-tick window at their crossing with the moving left edge. There
is no restriction on the initial cells to the right of that edge.
-/
namespace Rule30.Transit.Front
open Rotor.Front.Pair.Compass.Four (joinBit stripe)
open Plan.Packed (ones ones_bit)
open Ruler (frame)
open Center (Edge)

variable {x : Row} {a j : Int} {p t s i k : Nat} {b c : Bool}

def lane (x : Row) (a : Int) := StripBits.number (fun i => x (a+1+i)) 13

theorem lane.lt (x : Row) (a : Int) : lane x a<lanes := StripBits.small ..

private theorem strip_bit (j n : Nat) (lt : k<lanes) (h : i<n) :
    (strip j n).testBit (lanes*i+k)=k.testBit (j+i) := by
  induction n generalizing j i with
  | zero => omega
  | succ n ih =>
    rw [strip]
    cases i with
    | zero =>
      rw [Nat.mul_zero,Nat.zero_add,joinBit.here lt,Nat.add_zero]
      exact stripe.correct _ _ _ lt
    | succ i =>
      rw [joinBit.later,ih _ (by omega),show j+1+i=j+(i+1) by omega]

theorem start_bit (e : Edge x a) (h : i<14) :
    start.testBit (lanes*i+lane x a)=x (a+i) := by
  rw [start]
  cases i with
  | zero =>
    rw [Nat.mul_zero,Nat.zero_add,joinBit.here (lane.lt ..),ones_bit,
      decide_eq_true (lane.lt ..)]
    simpa using e.1.symm
  | succ i =>
    rw [joinBit.later,strip_bit _ _ (lane.lt ..) (by omega),Nat.zero_add,lane,
      StripBits.label _ _ _ (by omega)]
    congr 1
    omega

theorem trajectory (e : Edge x a) (t : Nat) (h : i<14) :
    (row t).testBit (lanes*i+lane x a)=run x t (a-t+i) := by
  have lt := lane.lt x a
  induction t generalizing i with
  | zero => simpa [run,row] using start_bit e h
  | succ t ih =>
    rw [row,advance,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftLeft,
      Nat.testBit_shiftLeft,run,step,localRule]
    match i with
    | 0 =>
      rw [decide_eq_false (by unfold lanes at *;omega),Bool.false_and,
        decide_eq_false (by unfold lanes at *;omega),Bool.false_and,ih (by omega),
        (e.after t).2 (a-↑(t+1:Nat)+↑(0:Nat)-1) (by omega),
        (e.after t).2 (a-↑(t+1:Nat)+↑(0:Nat)) (by omega),
        show a-↑(t+1:Nat)+↑(0:Nat)+1=a-↑t+↑(0:Nat) by omega]
    | 1 =>
      rw [decide_eq_false (by unfold lanes at *;omega),Bool.false_and,
        decide_eq_true (by omega),Bool.true_and,
        show lanes*1+lane x a-lanes=lanes*0+lane x a by omega,ih (by omega),ih h,
        (e.after t).2 (a-↑(t+1:Nat)+↑(1:Nat)-1) (by omega),
        show a-↑(t+1:Nat)+↑(1:Nat)=a-↑t+↑(0:Nat) by omega,
        show a-↑t+↑(0:Nat)+1=a-↑t+↑(1:Nat) by omega]
    | i+2 =>
      rw [decide_eq_true (by unfold lanes;omega),Bool.true_and,
        decide_eq_true (by unfold lanes;omega),Bool.true_and,
        show lanes*(i+2)+lane x a-2*lanes=lanes*i+lane x a by unfold lanes;omega,
        show lanes*(i+2)+lane x a-lanes=lanes*(i+1)+lane x a by unfold lanes;omega,
        ih (by omega),ih (by omega),ih h]
      congr 2 <;> first | omega | (congr 1 <;> omega)

private theorem select_read (e : Edge x a) (lt : i<14)
    (u : (select t i b).testBit (lane x a)=true) :
    run x t (a-t+i)=b := by
  rw [select,Nat.testBit_xor,Nat.testBit_shiftRight,trajectory e t lt] at u
  cases b <;> simpa [ones_bit,lane.lt] using u

private theorem seen_at (r : (seen p b c s).testBit k=true) :
    ∃ u, u<s ∧ (matchesAt p b c u).testBit k=true := by
  induction s with
  | zero => simp [seen] at r
  | succ s ih =>
    rw [seen,Nat.testBit_or,Bool.or_eq_true] at r
    rcases r with a|a
    · obtain ⟨u,v,q⟩ := ih a
      exact ⟨u,by omega,q⟩
    exact ⟨s,by omega,a⟩

private theorem crossing (e : Edge x a) (v : p<2) (nz : (b || c)=true) :
    ∃ u : Nat, p+2*u+1<14 ∧
      run x (8+u) (a-↑(8+u:Nat)+↑(p+2*u:Nat))=b ∧
      run x (8+u) (a-↑(8+u:Nat)+↑(p+2*u+1:Nat))=c := by
  have q := congrArg (fun w : Nat => w.testBit (lane x a)) (checked ⟨p,v⟩ b c nz)
  simp only [Nat.testBit_and,ones_bit,decide_eq_true (lane.lt ..),Bool.and_true] at q
  obtain ⟨u,_,h⟩ := seen_at q
  rw [matchesAt] at h
  split at h
  next z =>
    rw [Nat.testBit_and,Bool.and_eq_true] at h
    exact ⟨u,z,select_read e (by omega) h.1,select_read e z h.2⟩
  simp at h

/-- An eight-tick window on a single physical orbit, without any
intervention, regardless of the initial state to the right. -/
theorem pairs (e : Edge x a) (far : j+15≤a) (b c : Bool) :
    ∃ t : Nat, a-3≤j+2*t ∧ j+2*t≤a+12 ∧
      frame x t j=b ∧ frame x t (j+1)=c := by
  let n := ((a-j-15)/2).toNat
  let p := (j+2*n+16-a).toNat
  have v : p<2 := by unfold p n;omega
  have d : j+2*n=a-16+↑p := by unfold p n;omega
  by_cases nz : (b || c)=true
  · obtain ⟨u,h,z,y⟩ := crossing (e.after n) v nz
    refine ⟨n+(8+u),by omega,by omega,?_,?_⟩
    · rw [frame,run_add,← z];congr 1;omega
    rw [frame,run_add,← y];congr 1;omega
  obtain ⟨rfl,rfl⟩ : b=false ∧ c=false := by cases b <;> cases c <;> simp_all
  let t := n+(7-p)
  refine ⟨t,by unfold t;omega,by unfold t;omega,?_,?_⟩
  · exact (e.after t).2 _ (by unfold t;omega)
  exact (e.after t).2 _ (by unfold t;omega)

end Rule30.Transit.Front
