import Rule30.CompassGrowthCounterRacePairTagShiftEchoLapStart

/-!
Optional external observer. A single cursor waits at the
rightmost marker and sprints at speed two after the turn.
Three other markers always advance at unit speed. All
directions, mode changes and aperture boundaries are
controlled by marker meetings. No marker edits the row.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Echo
namespace Lap
namespace Cursor

inductive Stage
  | original
  | child
  | loop
  deriving DecidableEq

def Stage.next : Stage → Stage
  | .original => .child
  | _ => .loop

def stage : Nat → Stage
  | 0 => .original
  | 1 => .child
  | _ => .loop

structure State where
  q : Int
  front : Int
  pivot : Int
  stop : Int
  sprint : Bool
  age : Stage

def launch (x : Int) (m c : Nat) : State :=
  ⟨x,x,x-↑(11*c:Nat),x-↑(22*(m+1):Nat),false,.original⟩

def advance (s : State) : State :=
  let rush := s.q==s.pivot || (s.sprint && !(s.q==s.front))
  let y := s.q+(if rush then 2 else 0)
  ⟨y,s.front+1,s.pivot+1,s.stop+1,rush,if y==s.front+1 then s.age.next else s.age⟩

def inside (s : State) := !s.sprint && decide (s.stop<s.q) || s.q==s.front

def walk (s : State) : Nat → State
  | 0 => s
  | t+1 => advance (walk s t)

def pose (x : Int) (m c k u : Nat) : State :=
  let y := x+↑(delay c*k)
  ⟨y+2*↑(u-11*c:Nat),y+↑u,y+↑u-↑(11*c:Nat),y+↑u-↑(22*(m+1):Nat),
    decide (11*c<u ∨ u=0 ∧ 0<k),stage k⟩

variable {m c k u : Nat} {x : Int}

theorem progress (l : u+1<delay c) :
    advance (pose x m c k u)=pose x m c k (u+1) := by
  unfold delay at l
  have p : ((pose x m c k u).q==(pose x m c k u).pivot ||
      ((pose x m c k u).sprint && !((pose x m c k u).q==(pose x m c k u).front))) =
        decide (11*c≤u) := by
    apply Bool.eq_iff_iff.mpr
    simp [pose]
    omega
  rw [advance,p]
  dsimp only [pose]
  by_cases e : 11*c≤u
  · rw [decide_eq_true e,if_pos rfl,if_neg (by simp;omega),
      decide_eq_true (by omega)]
    congr 1 <;> omega
  rw [decide_eq_false e,if_neg (by decide),if_neg (by simp;omega),
    decide_eq_false (by omega)]
  congr 1 <;> omega

theorem restart (p : 0<c) :
    advance (pose x m c k (delay c-1))=pose x m c (k+1) 0 := by
  have f : (stage k).next=stage (k+1) := by
    match k with
    | 0 | 1 | _+2 => rfl
  have h : 2*(delay c-1-11*c)+2=delay c := by unfold delay;omega
  have a : (11*c<delay c-1 ∨ delay c-1=0 ∧ 0<k) := by unfold delay;omega
  rw [advance]
  dsimp only [pose]
  rw [decide_eq_true a,show (x+↑(delay c*k)+2*↑(delay c-1-11*c:Nat)==
    x+↑(delay c*k)+↑(delay c-1:Nat))=false by simp;omega]
  simp only [Bool.not_false,Bool.and_true,Bool.or_true,if_true,Nat.mul_succ]
  rw [if_pos (by simp;unfold delay at *;omega),f,decide_eq_true (by simp)]
  congr 1 <;> unfold delay at * <;> omega

theorem cycle (p : 0<c) (l : u<delay c) :
    walk (launch x m c) (delay c*k+u)=pose x m c k u := by
  have h (k : Nat) (q : walk (launch x m c) (delay c*k)=pose x m c k 0)
      (u : Nat) (e : u<delay c) :
      walk (launch x m c) (delay c*k+u)=pose x m c k u := by
    induction u with
    | zero => exact q
    | succ u ih => rw [←Nat.add_assoc,walk,ih (by omega),progress e]
  refine h k ?_ u l
  induction k with
  | zero => simp [walk,launch,pose,stage]
  | succ k ih =>
    rw [Nat.mul_succ,show delay c*k+delay c=delay c*k+(delay c-1)+1 by omega,
      walk,h k ih _ (by omega),restart p]

theorem pair (p : 2*(m+1)≤c) (j : Nat) (l : j<c) :
    let s := walk (launch x m c) (delay c*k+22*j)
    s.age=stage k ∧ inside s=decide (j≤m) ∧
      (j≤m → s.q=x+↑(delay c*k) ∧ (advance s).q=x+↑(delay c*k)) := by
  dsimp only
  rw [cycle (by omega) (by unfold delay;omega)]
  refine ⟨rfl,?_,?_⟩
  · apply Bool.eq_iff_iff.mpr
    simp [pose,inside];omega
  intro e
  rw [progress (by unfold delay;omega)]
  dsimp only [pose]
  constructor <;> omega

end Cursor

end Lap

end Echo

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
