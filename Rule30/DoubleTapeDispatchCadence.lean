import Rule30.DoubleTapeDispatchStation

/-! Stationary observations of an indefinitely running arithmetic
cycle. The two copies, one on each lane, have a common site and
each is essential for every subsequent copy. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Ring
set_option Elab.async false

def date (i : Nat) := 26667*(i/2)+(if Loop.clock i then 13340 else 0)
def phase (q : Bool) (i : Nat) := q ^^ decide (2≤i%4)
def readAt (i : Nat) := date i+1211
def change (x : Row) (i : Nat) := flip (run x (readAt i)) 0

theorem date.next (i : Nat) : date (i+1)=date i+duration (Loop.clock i) := by
  rw [date,date,Loop.clock.next]
  cases h : Loop.clock i <;> simp only [times.1,times.2.1,Bool.not_true,Bool.not_false,
    if_true,if_false,Bool.false_eq_true]
  all_goals simp [Loop.clock] at h;omega

theorem phase.next (q : Bool) (i : Nat) : phase q (i+1)=(phase q i ^^ Loop.clock i) := by
  unfold phase Loop.clock
  cases q <;> simp <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega

theorem date.long (i : Nat) : 1211≤duration (Loop.clock i) := by
  cases Loop.clock i <;> decide

variable {x : Row} {q : Bool}

theorem At.every (h : At x false q) (i : Nat) :
    At (run x (date i)) (Loop.clock i) (phase q i) := by
  induction i with
  | zero =>
    rw [show date 0=0 by decide,show Loop.clock 0=false by decide,
      show phase q 0=q by cases q <;> decide]
    exact h
  | succ i ih =>
    rw [date.next,run_add,Loop.clock.next,phase.next]
    exact ih.step.2.1

theorem At.write (h : At x false q) (i : Nat) :
    let z := view (run x (date i)) (Loop.clock i)
    let w := view (run x (date (i+1))) (Loop.clock (i+1))
    Gate z (Loop.clock i) ∧ count z=(2*q.toNat+i)%4 ∧
    count w+4*(written z).toNat=count z+1 ∧
    run x (readAt i) 0=(!phase q (i+1)) ∧
    written z=(run x (readAt i) 0 && Loop.clock i) := by
  obtain ⟨a,b,d⟩ := (h.every i).read
  have l := (h.every (i+1)).read.1
  dsimp only
  rw [a,l,readAt,run_add,d,b,Loop.clock.next,phase.next]
  refine ⟨(h.every i).step.1,?_,?_,rfl,rfl⟩
  · unfold phase Loop.clock
    cases q <;> by_cases u : i%2=1 <;> by_cases v : 2≤i%4 <;>
      simp [u,v] <;> omega
  cases phase q i <;> cases Loop.clock i <;> decide

theorem At.edited (h : At x false q) (i k : Nat) (lt : i<k) :
    At (run (change x i) (date k-readAt i)) (Loop.clock k) (!phase q k) ∧
    readAt i≤date k := by
  induction k with
  | zero => omega
  | succ k ih =>
    have a := date.long k
    by_cases e : i=k
    · subst k
      have u := (h.every i).step.2.2
      rw [switch,←run_add] at u
      rw [date.next,Loop.clock.next,phase.next,change,readAt,
        show date i+duration (Loop.clock i)-(date i+1211)=duration (Loop.clock i)-1211 by omega]
      exact ⟨u,by omega⟩
    obtain ⟨f,r⟩ := ih (by omega)
    have v := f.step.2.1
    rw [date.next,Loop.clock.next,phase.next,
      show date k+duration (Loop.clock k)-readAt i=date k-readAt i+duration (Loop.clock k) by omega,
      run_add,show (!(phase q k ^^ Loop.clock k))=((!phase q k) ^^ Loop.clock k) by
        cases phase q k <;> cases Loop.clock k <;> decide]
    exact ⟨v,by omega⟩

theorem At.persistent (h : At x false q) (i k : Nat) (lt : i<k) :
    run (change x i) (readAt k-readAt i) 0=(!run x (readAt k) 0) := by
  obtain ⟨f,r⟩ := h.edited i k lt
  have e := (h.every k).read.2.1
  have b := f.read.2.1
  rw [readAt,show date k+1211-readAt i=date k-readAt i+1211 by omega,
    run_add,run_add,b,e]
  cases phase q k <;> cases Loop.clock k <;> decide

theorem At.overflow (h : At x false q) (n : Nat) :
    run x (14551+53334*n) 0=q ∧ run x (41218+53334*n) 0=(!q) := by
  have m (a : Nat) := (h.write a).2.2.2.1
  have first : readAt (4*n+1)=14551+53334*n := by
    unfold readAt date
    rw [show Loop.clock (4*n+1)=true by simp [Loop.clock];omega]
    simp;omega
  have next : readAt (4*n+3)=41218+53334*n := by
    unfold readAt date
    rw [show Loop.clock (4*n+3)=true by simp [Loop.clock];omega]
    simp;omega
  rw [←first,←next,m,m,phase,phase,decide_eq_true (by omega : 2≤(4*n+1+1)%4),
    decide_eq_false (by omega : ¬2≤(4*n+3+1)%4)]
  cases q <;> decide

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Ring
