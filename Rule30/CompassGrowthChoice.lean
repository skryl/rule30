import Rule30.CompassGrowthLoop

/-!
Two returns at each level. On the first, the upper transfer test
closes the leg and the whole balance is transferred once more.
On the second, the deeper test closes the leg after any growth.
The first/second label here indexes the proof. The physical choice
of the closing test uses the lower tap itself.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Choice
open Ruler (frame add)

structure Visit where
  j : Nat
  out : Bool
  second : Bool
  age : Nat
  deriving DecidableEq

def Visit.point (v : Visit) : Point := ⟨v.j,v.out,v.age⟩
def Visit.control (v : Visit) := if v.out then v.j else if v.second then v.j+1 else v.j
def Visit.phase (v : Visit) := if v.out then (if v.second then 7 else 5)
                               else (if v.second then 8 else 6)

variable (d : Deck)

def Valid (v : Visit) : Prop := d.start≤v.age ∧ v.age≤d.finish v.control
def time (v : Visit) := v.phase*d.period v.j + v.age
def row (v : Visit) := frame d.tape.e.seed (time d v)
def report (v : Visit) := d.report v.point
def entry (j : Nat) (out second : Bool) : Visit := ⟨j,out,second,d.start⟩
def turn (v : Visit) : Visit :=
  if v.out then entry d v.j false v.second
  else if v.second then entry d (v.j+1) true false
  else entry d v.j true true
def next (v : Visit) :=
  if v.age=d.finish v.control then turn d v else {v with age:=v.age+1}
def cost (v : Visit) := time d (next d v)-time d v

theorem first (j : Nat) (o s : Bool) : Valid d (entry d j o s) :=
  ⟨Nat.le_refl _,(d.bounds _).2.1⟩

theorem upper (v : Visit) : d.finish v.j≤d.finish v.control := by
  have := d.longer v.j
  unfold Visit.control Deck.finish
  split
  · exact Nat.le_refl _
  split <;> omega

theorem lower (v : Visit) : d.finish v.control≤d.finish (v.j+1) := by
  have := d.longer v.j
  unfold Visit.control Deck.finish
  split
  · omega
  split <;> omega

theorem interval {v : Visit} (h : Valid d v) :
    5*d.period v.j<time d v ∧ time d v<10*d.period v.j := by
  have a := (d.bounds v.j).1
  have b := (d.bounds (v.j+1)).2.2
  have c := lower d v
  rw [d.double] at b
  unfold Valid at h
  unfold time Visit.phase
  cases o : v.out <;> cases s : v.second <;> simp <;> omega

theorem fresh {v : Visit} (h : Valid d v) : Valid d (next d v) := by
  rw [next]
  split
  · rw [turn]
    split
    · exact first _ _ _ _
    split <;> exact first _ _ _ _
  change d.start≤v.age+1 ∧ v.age+1≤d.finish v.control
  unfold Valid at h
  omega

theorem turn_time (v : Visit) :
    time d (turn d v)=v.phase*d.period v.j+d.period v.control+d.start := by
  cases o : v.out <;> cases s : v.second <;>
    simp [time,turn,entry,Visit.control,Visit.phase,o,s,d.double] <;> omega

theorem duration (v : Visit) :
    cost d v=if v.age=d.finish v.control then d.period v.control+d.start-v.age else 1 := by
  rw [cost,next]
  split
  · rw [turn_time,time];omega
  change v.phase*d.period v.j+(v.age+1)-(v.phase*d.period v.j+v.age)=1
  omega

theorem step (v : Visit) :
    0<cost d v ∧ frame (row d v) (cost d v)=row d (next d v) := by
  have a : 0<cost d v := by
    rw [duration d v]
    have := (d.bounds v.control).2.2
    split <;> omega
  refine ⟨a,?_⟩
  rw [row,←add,row,cost]
  have b : time d v<time d (next d v) := Nat.lt_of_sub_pos a
  rw [Nat.add_sub_of_le (Nat.le_of_lt b)]

def elapsed (v : Visit) : Nat → Nat
  | 0 => 0
  | n+1 => cost d v+elapsed (next d v) n

theorem trajectory {v : Visit} (h : Valid d v) (k : Nat) :
    let w := iterateSource (next d) v k
    k≤elapsed d v k ∧ Valid d w ∧
      time d v+elapsed d v k=time d w ∧ frame (row d v) (elapsed d v k)=row d w := by
  induction k generalizing v with
  | zero => exact ⟨Nat.zero_le _,h,rfl,Ruler.origin _⟩
  | succ k ih =>
    obtain ⟨a,b⟩ := step d v
    simp only [iterateSource,elapsed,add,b]
    obtain ⟨e,f,g,u⟩ := ih (fresh d h)
    unfold cost at a ⊢
    exact ⟨by omega,f,by omega,u⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Choice
