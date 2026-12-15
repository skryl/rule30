import Rule30.TwoSixValveNativeNextGate

/-!
One unit-speed probe can collect both DECY commands and the
three priority signals. It starts at the initial right edge.
Its change of direction depends only on the load pulse.
-/
namespace Rule30.Two.Six.Valve.Native.Next
open Ray.Field (Board)
open Ruler (frame)
open Track (Machine)

def path (a : Nat) : Track.Path := fun t =>
  if t≤22 then 14-(t:Int)
  else if t≤a+27 then -8
  else if t≤a+97 then -9
  else if t=a+98 then -11
  else if t≤a+153 then -12
  else -14

def sensor (s : Board) (a k : Nat) := Pipe.live s (path a (a+k)) (a+k)
def one (s : Board) (a : Nat) := sensor s a 27
def two (s : Board) (a : Nat) := (!sensor s a 153) && sensor s a 193

theorem starts (a : Nat) : path a 0=14 := by simp [path]

theorem speed (a : Nat) : Mux.Walk.UnitSpeed (path a) := by
  intro t
  unfold path
  split <;> split <;> repeat' first | omega | split

theorem sample (s : Board) (a : Nat) :
    one s a=dec1 (frame s.row a) ∧ two s a=dec2 (frame s.row a) := by
  have u : path a (a+27)= -8 := by unfold path;split <;> first | rfl | omega | simp
  have v : path a (a+153)= -12 := by unfold path;split <;> repeat' first | omega | split
  have w : path a (a+193)= -14 := by unfold path;split <;> repeat' first | omega | split
  rw [(locations s.row a).1,(locations s.row a).2]
  simp only [one,two,sensor,Pipe.live,u,v,w,
    show -8+↑(a+27:Nat)=↑a+19 by omega,
    show -12+↑(a+153:Nat)=↑a+141 by omega,show -14+↑(a+193:Nat)=↑a+179 by omega,and_self]

theorem priority (s : Board) (a : Nat) :
    Priority.read (frame s.row a)=⟨one s a,sensor s a 51,sensor s a 97⟩ := by
  have u : path a (a+27)= -8 := by unfold path;split <;> repeat' first | omega | split
  have v : path a (a+51)= -9 := by unfold path;split <;> repeat' first | omega | split
  have w : path a (a+97)= -9 := by unfold path;split <;> repeat' first | omega | split
  rw [Priority.locations]
  simp only [one,sensor,Pipe.live,u,v,w,
    show -8+↑(a+27:Nat)=↑a+19 by omega,
    show -9+↑(a+51:Nat)=↑a+42 by omega,show -9+↑(a+97:Nat)=↑a+88 by omega]

variable {x y : Nat} {u : Machine 0}

theorem commands (r : Track.Reach (board x y) program (state x y) 0 u) :
    one (board x y) u.port.now=decide (0<y) ∧ two (board x y) u.port.now=decide (1<y) := by
  rw [(sample ..).1,(sample ..).2]
  exact ⟨(loaded r).first,(loaded r).second⟩

theorem on_time (r : Track.Reach (board x y) program (state x y) 0 u) (z : Track.Line) :
    u.port.now+193<Track.launch u.port z 0 ∧
    Track.launch u.port z 193=Track.launch u.port z 0 := by
  have := Priority.setup r
  unfold Track.launch
  omega

end Rule30.Two.Six.Valve.Native.Next
