import Rule30.BobbinRelayRailTwinStageRaceOpposedKeepRead

/-!
For each chosen bound N, one uniform inverse phase puts an entire
square of independently selectable operands at the gate. The phase
is constant over the square. Its width remains finite, and the
entire western half-line can be fixed for all N and operands.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Keep
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


namespace Grid

def first (N i j : Nat) := 15*i+53*(N-j)
def second (N i j : Nat) := 11*(N-i)+44*j
def phase (N : Nat) := 1496*N+10
def west (N i j : Nat) := cut (first N i j) (second N i j)
def front (N i : Nat) := 10241*N+67+231*i
def back (j : Nat) := 154*j
def saved (N i j : Nat) := if j=0 then 0 else front N i
def horizon (N : Nat) := 1474+400000*N

def tape (N i j : Nat) (s : Tape) := Rec.concat
  (passes (east false false (first N i j)) (15*phase N+2)) (west N i j) (stock s)
def config (N i j : Nat) (s : Tape) :=
  shift (row (tape N i j s)) (west N i j)

variable {N i j r : Nat}

theorem positive (N i j : Nat) : 2≤west N i j := large _ _

theorem split (N i j : Nat) (s : Tape) : drop (tape N i j s) (west N i j)=stock s :=
  Rec.tail _ _ _

theorem fixed (N i j r : Nat) (s : Tape) :
    config N i j s (-↑r)=stock s r := by
  rw [config,shift,RingScan.row,if_neg (by omega),
    show (-(-↑r-↑(west N i j):Int)).toNat=west N i j+r by omega]
  exact congrFun (split N i j s) r

theorem square (u : i≤N) (v : j≤N) (s : Tape) :
    Joint (steps (tape N i j s) 2) (west N i j) (front N i) (back j) false := by
  have a : Turn.front false (first N i j) (second N i j)+phase N=front N i := by
    simp [Turn.front,Turn.speed,first,second,phase,front]
    omega
  have b : Turn.back false (first N i j) (second N i j)=phase N+back j := by
    simp [Turn.back,Stage.rate,first,second,phase,back]
    omega
  have h := prepared (positive N i j) (Turn.always false false (first N i j) (second N i j))
    (r:=phase N) (by rw [b];omega) s
  rw [a,b,Nat.add_sub_cancel_left] at h
  refine transport (positive N i j) (through ?_ 2) h
  intro r l
  rw [retime,tape,Rec.concat,Rec.concat,if_pos l,if_pos l]
  rfl

theorem gate (u : i≤N) (v : j≤N) (s : Tape) :
    Pair (steps (tape N i j s) 122) (west N i j+174)
      (Turn.lead false) (marker (j==0)) (saved N i j) (back j+10) ∧
    drop (steps (tape N i j s) 122) (west N i j+174)=s := by
  have h := both (positive N i j) (by unfold front;omega) (square u v s) (split N i j s)
  have e : result (front N i) (back j)=saved N i j := by
    simp [result,saved,back,show 154*j=0 ↔ j=0 by omega]
  have f : (back j==0)=(j==0) := by cases j <;> simp [back] <;> omega
  rw [e,f] at h
  exact h

theorem readFront (u : i≤N) (v : j≤N) (s : Tape) (l : r≤saved N i j) :
    Rule30.run (config N i j s) (122+15*r) (↑(122+15*r:Nat)-173)=(r != saved N i j) :=
  frontRead (gate u v s).1 l

theorem readBack (u : i≤N) (v : j≤N) (s : Tape) (l : r≤back j+10) :
    let t := 122+date (horizon N) (15*r+5)
    Rule30.run (config N i j s) t (↑t-173)=(r==back j+10) := by
  refine rearRead (gate u v s).1 l ?_ ?_
  · unfold west cut Turn.last Stage.ray first second horizon
    omega
  unfold horizon back at *
  omega

end Grid
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Keep
