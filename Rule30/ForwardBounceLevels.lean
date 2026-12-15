import Rule30.ForwardBounceMove

/-!
The late openings have exactly the same three local read cases as
ordinary openings. A run of two records reaches a genuine empty
report even though the opening itself is deliberately much later
than the initial Queue launch.
-/
namespace Rule30.ForwardBounce
open Rotor.Front.Pair.Compass
open Queue (launch limit body)
open Pulse (Word)

def AtLevel (s j : Nat) := ∃ m : Nat, s=2^j*(2*m+1)

def point (late : Bool) (n : Nat) (w : Word) :=
  if late then date n w else stage n w

def dock (late : Bool) (n : Nat) (w : Word) :=
  if late then base n w else launch (3*n) w

private theorem raised {s j n : Nat} {w : Word} (a : AtLevel s j)
    (b : j≤level n w+3) : AtLevel (16*scale n w+s) j := by
  obtain ⟨m,e⟩ := a
  let k := level n w+3-j
  have h : 16*scale n w=2^j*(2^k*2) := by
    rw [←Nat.mul_assoc,←Nat.pow_add,show j+k=level n w+3 by dsimp [k];omega,
      Nat.pow_add,show 2^3=8 from rfl,scale];omega
  refine ⟨2^k+m,?_⟩
  rw [h,e,←Nat.mul_add]
  congr 1
  omega

theorem dock_level (late : Bool) (n : Nat) (w : Word) : AtLevel (dock late n w) (3*n) := by
  have a : AtLevel (launch (3*n) w) (3*n) :=
    ⟨body w/2,by rw [Queue.formula,Queue.twice]⟩
  cases late
  · exact a
  exact raised (n:=n) (w:=w) a (by unfold level limit;omega)

theorem point_dock (late : Bool) (n : Nat) (w : Word) :
    point late n w=dock late n w+2^(3*n) := by
  cases late <;> rfl

theorem one_date (late : Bool) (n : Nat) (w : Word) :
    point late n (true::w)=dock late (n+1) w := by
  have a := Queue.pop (3*n) true w
  rw [Queue.skip,if_pos rfl] at a
  cases late
  · change stage _ _=launch _ _
    rw [stage,a,Nat.mul_succ]
  change date _ _=base _ _
  rw [date,base,base,scale,scale,level_pop,Nat.add_assoc,a,Nat.mul_succ]

theorem zero_date (late : Bool) (n : Nat) (w : Word) :
    point late n (false::w)+2^(3*n+1)=dock late (n+1) w := by
  have a := Queue.pop (3*n) false w
  rw [Queue.skip,if_neg (by decide)] at a
  cases late
  · change stage _ _+_=launch _ _
    rw [stage,Nat.mul_succ];omega
  change date _ _+_=base _ _
  rw [date,base,base,scale,scale,level_pop,Nat.mul_succ];omega

theorem zero_level (late : Bool) (n : Nat) (w : Word) :
    AtLevel (point late n (false::w)) (3*n+1) := by
  have a : AtLevel (stage n (false::w)) (3*n+1) := ⟨1+2*body w,Queue.pause _ _⟩
  cases late
  · exact a
  change AtLevel (date _ _) _
  rw [date_stage]
  exact raised (n:=n) (w:=false::w) a (by unfold level limit;omega)

theorem nil_date (late : Bool) (n : Nat) :
    point late n []=(if late then 18 else 2)*2^(3*n) := by
  cases late
  · change stage _ _=2*_
    rw [stage,Queue.vacant];omega
  change date _ _=18*_
  rw [date,base,Queue.vacant,scale,show level n []=3*n by simp [level,limit]];omega

theorem nil_level (late : Bool) (n : Nat) : AtLevel (point late n []) (3*n+1) := by
  refine ⟨if late then 4 else 0,?_⟩
  rw [nil_date,Nat.pow_succ]
  split <;> omega

theorem nil_next (late : Bool) (n : Nat) :
    AtLevel (point late n []+2^(3*n+1)) (3*n+2) := by
  refine ⟨if late then 2 else 0,?_⟩
  rw [nil_date,Nat.pow_succ,Nat.pow_succ,Nat.pow_succ]
  split <;> omega

def depth (n : Nat) (w : Word) :=
  if w.head?.getD false then 3*(n+1) else 3*n+1

theorem point_depth (late : Bool) (n : Nat) (w : Word) :
    AtLevel (point late n w) (depth n w) := by
  cases w with
  | nil => exact nil_level late n
  | cons b w =>
    cases b
    · exact zero_level .. 
    rw [one_date]
    exact dock_level ..

theorem deeper (n : Nat) (w v : Word) : depth n w≤depth n (w++v) := by
  cases w with
  | nil =>
    change 3*n+1≤depth n v
    unfold depth
    split <;> omega
  | cons => exact Nat.le_refl _

theorem residue (n : Nat) : 2^(3*n)%7=1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.mul_succ,Nat.pow_add,Nat.mul_mod,ih];decide

theorem residue_one (n : Nat) : 2^(3*n+1)%7=2 := by
  rw [Nat.pow_succ,Nat.mul_mod,residue];decide

theorem residue_two (n : Nat) : 2^(3*n+2)%7=4 := by
  rw [Nat.pow_add,Nat.mul_mod,residue];decide

end Rule30.ForwardBounce
