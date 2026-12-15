import Rule30.ForwardLoomForgeEdit
import Rule30.ForwardLoomForgeHead

/-! Each input letter changes a single initial cell. Replacing it
when the head opens gives the ordinary evolution of the edited
input, including every later command. -/
namespace Rule30.ForwardLoom.Forge

variable {w : Word} {i : Nat} (l : i<w.length) (b : Bool)

include l

theorem loaded_set :
    line (w.set i b)=replace (line w) (↑w.length+↑i) (load w.length i b) := by
  funext j
  have a : (w.set i b).length=w.length := by simp
  by_cases e : j<↑w.length ∨ j≥2*↑w.length
  · rw [replace,if_neg (by omega),away _ _ e,away _ _ (by omega)]
  let k := (j-↑w.length).toNat
  have q : k<w.length := by unfold k;omega
  have d : k<(w.set i b).length := by omega
  have u := loaded (w.set i b) k d
  rw [a] at u
  rw [show j=↑w.length+↑k by unfold k;omega,u,replace,loaded w k q]
  rw [List.getElem_set]
  split
  · rename_i m;rw [if_pos (by omega),m]
  rw [if_neg (by omega)]

theorem read_set (k : Nat) (p : Int) (e : ↑k-p=↑w.length+↑i) :
    set (run (board w) (period*k)) (port p+offset w.length i-3) (!b)=
      run (board (w.set i b)) (period*k) := by
  have r : line w (↑k-p)=load w.length i w[i] := by rw [e,loaded w i l]
  rw [board,board,loaded_set l,←e]
  unfold offset load at *
  split at r
  · rename_i q
    rw [if_pos q,if_pos q,
      show port p+ -64-3=port p+(↑(17*0:Nat)-67) by omega]
    exact rear r b 0
  rename_i q
  rw [if_neg q,if_neg q,Int.add_zero]
  exact input r b

theorem initial_set :
    board (w.set i b)=set (board w)
      (port (-(↑w.length+↑i))+offset w.length i-3) (!b) :=
  (read_set l b 0 (-((w.length:Int)+(i:Int))) (by omega)).symm

theorem sender_set :
    set (run (board w) (period*i)) (head w.length i-3) (!b)=
      run (board (w.set i b)) (period*i) :=
  read_set l b i (-(w.length:Int)) (by omega)

end Rule30.ForwardLoom.Forge
