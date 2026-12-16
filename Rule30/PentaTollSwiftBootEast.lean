import Rule30.PentaTollSwiftBootAperture

/-! Exact recurrence on a single eastern half-row for a returning
receiver. The definition iterates only ordinary Rule 30 evolution
on a fixed left extension. The theorem identifies every iteration
with a later snapshot of the same untouched orbit. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot
open Rule30.HiddenTile
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000
namespace Attach

def input (b : Bool) (w : List Bool) : East := fun i => ((b::w)[i]?).getD false

theorem encode (y : Row) (b : Bool) (w : List Bool) :
    board y false (input b w)=row y b w := by
  funext i
  rw [board,row]
  split
  · rfl
  split
  · rename_i e l
    rw [Loop.row,if_pos l,Loop.left,if_neg e]
  rw [Loop.row,if_neg (by omega)]
  split
  · subst i;rfl
  rw [input,show (i-220).toNat=(i-221).toNat+1 by omega,List.getElem?_cons_succ]
  split
  · rename_i l
    rw [List.getElem?_eq_getElem l];rfl
  rename_i l
  rw [List.getElem?_eq_none (by omega)];rfl

theorem arm (p : Program) (s : Menu) (e : s 0=none) (q : Bool) (u : East) :
    Ready (run (board (supply p s 0) q u) 344) p s 0 (q,u 0) := by
  let x := board (supply p s 0) q u
  have f : Eye.Edge (Fir.view x (-59)) q := by
    intro k l
    rw [Fir.view,show x=board (supply p s 0) q u from rfl,board,if_neg (by omega),
      if_pos (by omega),show ((-59:Int)+(0+↑k)+59).toNat=k by omega]
  have a := Ring.settle (y:=supply p s 0) f (by
    intro i g
    rw [Fir.view,show x=board (supply p s 0) q u from rfl,board,if_pos (by omega),
      show (-59:Int)+i+59=i by omega])
  have m (z : Row) : Fir.view (Fir.view z (-59)) 59=z := by
    funext j
    rw [Fir.view,Fir.view,←Int.add_assoc]
    simp
  rw [drift,Fir.view_run,m,Fir.view,show (-59:Int)+279=220 by decide,
    show x 220=u 0 by rfl] at a
  rw [Ready,face,show openGroup s 0=true by simp [openGroup,fresh,e],cold]
  exact a

def step (y : Row) (d : Nat) (u : East) := east (run (board y false u) d)
def Closed (y : Row) (d : Nat) :=
  ∀u, run (board y false u) d=board y false (step y d u)
def iterate (y : Row) (d : Nat) (u : East) : Nat → East
  | 0 => u
  | n+1 => step y d (iterate y d u n)

variable {y : Row} {d : Nat}
theorem Closed.orbit (h : Closed y d) (u : East) (n : Nat) :
    run (board y false u) (d*n)=board y false (iterate y d u n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,run_add,ih,h,iterate]

theorem Closed.sample (h : Closed y d) (u : East) (n i : Nat) :
    run (board y false u) (d*n) (220+↑i)=iterate y d u n i := by
  rw [h.orbit]
  exact congrFun (extract _ _ _) i

theorem Closed.repeat (h : Closed y d) (u v : East) (n m : Nat) (i : Int) (l : i<220) :
    run (board y false u) (d*n) i=run (board y false v) (d*m) i := by
  rw [h.orbit,h.orbit,board,board,if_pos l,if_pos l]

theorem closes {p : Program} {s : Menu} {j : Nat} {x : Row} {a : Chart.Pair}
    (h : Ready (run x (344+length*j)) p s j a) (e : take s j=true)
    (t : supply p s (j+1)=y) (r : (p j).next a=false) (k : 344+length*j+138730=d) :
    run x d=board y false (east (run x d)) := by
  have z := pickup h e
  rw [t,r,←run_add,k] at z
  exact z

theorem all (h : ∀u,run (board y false u) d=board y false (east (run (board y false u) d))) :
    Closed y d := h

end Attach
end Rule30.Penta.Toll.Swift.Hold.Boot
