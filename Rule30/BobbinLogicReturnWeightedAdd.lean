import Rule30.BobbinLogicReturnWeighted

/-! The second pair of sweeps restores the central population and
deposits an arbitrary additional count, preserving its two neighbors. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Weighted
open Tail.Mirror (shift select)
open Drift (Sends)
open Reel (ticks)
set_option Elab.async false

def path : Bool → Tape
  | false => [2,4]
  | true => [4,0]

def fixL : Bool → Tape
  | false => [2,2]
  | true => [2,2,2,3,3]

def fixR : Bool → Tape
  | false => [3,3,3,3,1,1,1,3]
  | true => [3,3,3,2,2]

def deposit (a : Bool) (m : Nat) := ticks (mark a) m ++ fixR a

def left (a : Bool) (u : Tape) := hide (hide u++fixL a) ++ putL a
def right (b : Bool) (m : Nat) (v : Tape) :=
  putR b ++ wrap (deposit b m++wrap v)

def state (u : Tape) (n : Nat) (v : Tape) : State := ⟨2,mid u 0 n v⟩

theorem restore (a : Bool) (u v : Tape) (n m : Nat) :
    turns ⟨2,mid (hide u++fixL a) (mark a) n (deposit a m++wrap v)⟩ 2=
      state u (n+m) v := by
  have x : Sends [2,2] (fixL a) (path a) [] := by cases a <;> exact ⟨rfl,rfl⟩
  have y : Sends (path a) [mark a] (path a) [0] := by cases a <;> exact ⟨rfl,rfl⟩
  have z : Sends (path a) (fixR a) [2,2] [] := by cases a <;> exact ⟨rfl,rfl⟩
  apply two
  have h := (((reveal u).join x).join (Reel.copies y n)).join
    (((Reel.copies y m).join z).join (clear v))
  simpa only [mid,deposit,List.nil_append,List.append_nil,Reel.ticks_add,List.append_assoc] using h

theorem add (a : Bool) (u v : Tape) (n m : Nat) :
    turns (state (left a u) n (right a m v)) 4=state u (n+m) v := by
  rw [state,left,right,show 4=2+2 by rfl,turns.add,test,
    show select a a=2 by simp [select],show shift 2=id by funext i;decide +revert,
    List.map_id]
  exact restore a u v n m

/-- At the end of the comparison the two matched symbols choose
different register digits. Both later become zero again. -/
theorem stored (a : Bool) (u v : Tape) (n m : Nat) :
    turns (state (left a u) n (right a m v)) 2=
      ⟨2,mid (hide u++fixL a) (mark a) n (deposit a m++wrap v)⟩ := by
  rw [state,left,right,test,show select a a=2 by simp [select],
      show shift 2=id by funext i;decide +revert,List.map_id]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Weighted
