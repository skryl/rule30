import Rule30.Quad.GliderChoiceSeed

/-! A single turn on the two-speed Choice tape. The surrounding stations
all implement the identity. The marker is initially slow. An armed turn
makes it fast, and the identical stations retain that choice forever. -/
namespace Rule30.Quad.Glider.Echo
open Ruler (frame)
open Packet Choice

def wire : Choice.Stream := fun _ => (false,true)

def route (m : Nat) (b : Bool) : Choice.Stream :=
  fun i => (b && (i==m),true)

def left (k : Int) := road wire 0 k

def seed (m : Nat) (b : Bool) : Row := fun k =>
  if k<0 then road (route m b) 0 k
  else if k<42 then (Table.mark false).testBit k.toNat else false

theorem start (m : Nat) (b : Bool) : Machine (seed m b) 0 false (route m b) := by
  constructor
  · intro i hi
    have e : Table.span false ≤ 42 := by decide
    rw [seed,if_neg (by omega),if_pos (by omega),show ((0:Int)+↑i).toNat=i by omega]
  apply Tape.of_road
  intro k hk
  rw [seed,if_pos hk,Int.sub_zero]

theorem left_period (k : Int) (h : k<0) : left (k-213118) = left k := by
  let i := (-1-k).toNat/9266
  have a : (-1-(k-213118)).toNat/9266=i+23 := by unfold i;omega
  rw [left,left,road,road,a,show k-213118-site 0 (i+23)=k-site 0 i by unfold site;omega]
  exact lane_eq (false,true) _ (by unfold i;omega)

theorem tails (m : Nat) (b : Bool) (k : Int) :
    (k<0 → (k<site 0 m-2753 ∨ site 0 m≤k) → seed m b k=left k) ∧
    (42≤k → seed m b k=false) := by
  constructor
  · intro h e
    rw [seed,if_pos h,left,road,road]
    by_cases u : (-1-k).toNat/9266=m
    · rw [u]
      have f : k-site 0 m< -2753 := by unfold site at *;omega
      simp only [lane,if_pos f]
    rw [route,show ((-1-k).toNat/9266==m)=false by simp [u],Bool.and_false]
    rfl
  intro h
  rw [seed,if_neg (by omega),if_neg (by omega)]

theorem passive (m : Nat) : route m false=wire := rfl

theorem later (m : Nat) (b : Bool) : drop (route m b) (m+1)=wire := by
  funext i
  simp [drop,route,wire,show m+1+i≠m by omega]

theorem command (m : Nat) (b : Bool) (i : Nat) :
    state (route m b) false i = (b && decide (m<i)) := by
  induction i with
  | zero => simp [state]
  | succ i ih =>
    rw [state,ih,route]
    by_cases e : m<i
    · simp [e,show m<i+1 by omega,choose,Table.pick,show i≠m by omega]
    by_cases f : i=m
    · subst i
      simp [choose,Table.pick]
    simp [e,f,show ¬m<i+1 by omega,choose,Table.pick]

def elapsed (m : Nat) (b : Bool) (i : Nat) := if b then min m i else i

theorem waits (m : Nat) (b : Bool) (i : Nat) :
    count (route m b) false i=elapsed m b i := by
  induction i with
  | zero => simp [count,elapsed]
  | succ i ih =>
    rw [count,command,ih]
    cases b <;> by_cases e : m<i+1 <;> simp [elapsed,e] <;> omega

theorem arrival (m : Nat) (b : Bool) (i : Nat) :
    stamp (route m b) false i=7088*i+46*elapsed m b i := by
  rw [stamp,waits]

theorem slow (m : Nat) (b : Bool) (i : Nat) (e : i≤m) :
    Machine (frame (seed m b) (7134*i)) (site 0 i) false (drop (route m b) i) := by
  have g := ((start m b).run i).2
  rw [arrival,command,show elapsed m b i=i by simp [elapsed,Nat.min_eq_right e],
    show 7088*i+46*i=7134*i by omega] at g
  simpa [show ¬m<i by omega] using g

theorem onward (m : Nat) (b : Bool) (i : Nat) (e : m<i) :
    Machine (frame (seed m b) (7088*i+46*(if b then m else i))) (site 0 i) b wire := by
  have g := ((start m b).run i).2
  have h : drop (route m b) i=wire := by
    funext k
    simp [drop,route,wire,show i+k≠m by omega]
  rw [arrival,command,h,elapsed,Nat.min_eq_left (by omega : m≤i)] at g
  simpa [e] using g

end Rule30.Quad.Glider.Echo
