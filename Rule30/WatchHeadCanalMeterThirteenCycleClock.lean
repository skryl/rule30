import Rule30.WatchHeadCanalMeterThirteenCycleStop

/-! One schedule for all inputs. After the eight initial unit
steps the same three literal views repeat at gaps of 5, 7, 1 ticks. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Cycle
open Two (Data Start)
open Compass.Pulse (Word)

def time (k : Nat) :=
  if k<8 then k else date ((k-8)/3)+match (k-8)%3 with
    | 0 => 0
    | 1 => 5
    | _ => 12

def tape (x : Row) (k : Nat) : Word :=
  if k<8 then view x k else match (k-8)%3 with
    | 0 => two x
    | 1 => zero x
    | _ => one x

def readAt (y : Nat → Row) (k : Nat) := tape (y (time k)) k
def Covers (p : Data) (k : Nat) := k≤11 ∨ Two.positive p=false
def Aligned (y : Nat → Row) (p : Data) :=
  ∀k,Covers p k → readAt y k=(current p k).tape

variable {x : Row} {p : Data} {y : Nat → Row} {k : Nat}

theorem clock (j : Nat) :
    time (turn j)=date j ∧ time (turn j+1)=date j+5 ∧
    time (turn j+2)=date j+12 ∧ time (turn j+3)=date j+13 := by
  simp only [time,turn,if_neg (show ¬8+3*j<8 by omega),
    if_neg (show ¬8+3*j+1<8 by omega),if_neg (show ¬8+3*j+2<8 by omega),
    if_neg (show ¬8+3*j+3<8 by omega),date,
    show (8+3*j-8)%3=0 by omega,show (8+3*j+1-8)%3=1 by omega,
    show (8+3*j+2-8)%3=2 by omega,show (8+3*j+3-8)%3=0 by omega]
  omega

theorem increasing (k : Nat) : time k<time (k+1) := by
  by_cases l : k<8
  · by_cases h : k=7
    · rw [h];decide
    rw [time,if_pos l,time,if_pos (by omega)];omega
  let j := (k-8)/3
  obtain ⟨a,b,c,d⟩ := clock j
  have f : k=turn j ∨ k=turn j+1 ∨ k=turn j+2 := by unfold turn j;omega
  rcases f with h|h|h
  · rw [h,a,b];omega
  · rw [h,b,show turn j+1+1=turn j+2 by omega,c];omega
  rw [h,c,show turn j+2+1=turn j+3 by omega,d];omega

theorem readTurn (y : Nat → Row) (j : Nat) :
    readAt y (turn j)=two (y (date j)) ∧
    readAt y (turn j+1)=zero (y (date j+5)) ∧
    readAt y (turn j+2)=one (y (date j+12)) := by
  obtain ⟨a,b,c,_⟩ := clock j
  simp only [readAt,a,b,c]
  simp only [tape,turn,if_neg (show ¬8+3*j<8 by omega),
    if_neg (show ¬8+3*j+1<8 by omega),if_neg (show ¬8+3*j+2<8 by omega),
    show (8+3*j-8)%3=0 by omega,show (8+3*j+1-8)%3=1 by omega,
    show (8+3*j+2-8)%3=2 by omega]
  exact ⟨trivial,trivial,trivial⟩

theorem Waiting.read (a : Waiting y) (h : Two.positive p=false) (l : 8≤k) :
    readAt y k=(current p k).tape := by
  let j := (k-8)/3
  obtain ⟨r,s,u⟩ := readTurn y j
  obtain ⟨v,w,z⟩ := cycle h j
  obtain ⟨b,c,d⟩ := a.live j
  have f : k=turn j ∨ k=turn j+1 ∨ k=turn j+2 := by unfold turn j;omega
  rcases f with e|e|e
  · rw [e,r,v,b]
  · rw [e,s,w,c]
  rw [e,u,z,d]

theorem Stop.read (a : Stop y 0) (u : 8≤k) (v : k≤11) :
    readAt y k=(current (true,true) k).tape := by
  have f : k=8 ∨ k=9 ∨ k=10 ∨ k=11 := by omega
  rcases f with rfl|rfl|rfl|rfl
  · exact a.1
  · exact a.2.1
  · exact a.2.2.1
  exact a.2.2.2

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Cycle
