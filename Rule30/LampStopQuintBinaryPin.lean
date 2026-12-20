import Rule30.LampStopQuintBinaryRun
import Rule30.HiddenTileRelayPulse

/-!
The two commands differ on exactly one cell of the entire installed
row at entry. A change at any later action boundary also gives the
alternative computation, with no change to the remaining instructions.
-/
namespace Rule30.LampStop.Quint.Binary
open HiddenTile.Restart (Past)
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 1400000

variable {x y : Row} {j k : Int} {u v : List Bool} {s : State} {b : Bool}

theorem input (h : Fits x j (board j (b :: v) s)) : x (j-14)=b := by
  rw [h _ (by omega),board,view,if_pos (by omega),tape,pack]
  exact contact b (strip (fun _ _ => rfl))

theorem unchanged (j : Int) (b d : Bool) (v : List Bool) (i : Int) (l : i<j-14) :
    tape j (b :: v) i=tape j (d :: v) i := by
  rw [tape,tape,pack,pack]
  exact shared (changes b d) (strip (fun _ _ => rfl)) (strip (fun _ _ => rfl))
    (fix (j-4) b d 0 0 _ 6 (by decide)) _ l

theorem write (j : Int) (b d : Bool) (v : List Bool) (s : State) :
    put (board j (b :: v) s) (j-14) d=board j (d :: v) s := by
  funext i
  rw [put]
  split
  · rename_i z
    subst i
    exact (input (j:=j) (s:=s) (b:=d) (v:=v) (fun _ _ => rfl)).symm
  rename_i z
  rw [board,board,view,view]
  split
  · exact unchanged _ _ _ _ _ (by omega)
  rfl

theorem set (h : Fits x j (board j (b :: v) s)) (d : Bool) :
    Fits (put x (j-14) d) j (board j (d :: v) s) := by
  intro i l
  rw [←write j b d v s,put,put,h _ l]

def edited (x : Row) (j : Int) (u : List Bool) (d : Bool) :=
  put (run x (70*u.length)) (j-28*↑u.length-14) d

theorem command (h : Fits x j (board j (u ++ b :: v) s)) (d : Bool) :
    run x (70*u.length) (j-28*↑u.length-14)=b ∧
    Fits (run (edited x j u d) 70) (j-28*↑u.length-28)
      (board (j-28*↑u.length-28) v (advance d (eval u s))) := by
  have z := run_prefix h
  exact ⟨input z,one (set z d)⟩

theorem redirect (h : Fits x j (board j (u ++ b :: v) s)) (d : Bool) :
    run (edited x j u d) (70*v.length+60)
      (j-28*↑u.length-28*↑v.length-26)=decide (eval (u ++ d :: v) s=0) := by
  have z := read (set (run_prefix h) d) (by simp)
  rw [List.length_cons,show 70*(v.length+1)-10=70*v.length+60 by omega,
    show j-28*↑u.length-28*↑(v.length+1:Nat)+2=j-28*↑u.length-28*↑v.length-26 by omega] at z
  rw [append]
  exact z

private theorem far (m : Nat) (h : Past y k) (l : k≤j-4*↑m-13)
    (b : Bool) (s : State) : Past (pack j b s y m) (k-40*↑m) := by
  induction m generalizing j with
  | zero =>
    intro i g
    rw [pack,view,if_pos (by omega)]
    exact h i (by omega)
  | succ m ih =>
    have r := ih (j:=j-4) (by omega)
    intro i e
    rw [pack,plant,if_pos (by omega)]
    exact r.underneath (j:=j-3) (by omega) _ _ _ (by omega)

private theorem past (j : Int) (v : List Bool) : Past (tape j v) (j-13-308*↑v.length) := by
  induction v generalizing j with
  | nil => exact fun _ _ => rfl
  | cons b v ih =>
    rw [tape,List.length_cons,
      show j-13-308*↑(v.length+1:Nat)=j-28-13-308*↑v.length-40*↑(7:Nat) by omega]
    exact far 7 (ih (j-28)) (by omega) _ _

theorem exterior (j : Int) (v : List Bool) (s : State) :
    Past (board j v s) (j-13-308*↑v.length) ∧
    (∀i,j<i → board j v s i=false) ∧
    ∀r i,i<j-13 → board j v s i=board j v r i := by
  refine ⟨?_,?_,?_⟩
  · intro i l
    rw [board,view,if_pos (by omega)]
    exact past j v i l
  · intro i l
    rw [board,view,if_neg (by omega),if_neg (by omega)]
  intro r i l
  rw [board,board,view,view,if_pos l,if_pos l]

end Rule30.LampStop.Quint.Binary
