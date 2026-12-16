import Rule30.PentaTollSwiftBootCycle
import Rule30.PentaTollSwiftBootLoopTable

/-! Physical initialization of the repeated receiver. Its first
pickup agrees exactly with the terminal comparator on the same
input. Every finite number of cycles has an explicit finite cone. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Cycle
open Rule30.HiddenTile
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

def row (b : Bool) (w : List Bool) : Row := fun i =>
  if i< -59 then Ring.west (supply cards menu 0) (i+59) else Loop.row b w i

def trial (k : Nat) (b : Bool) (w : List Bool) : Row := fun i =>
  if i < -↑(344+834444*k:Nat) then false
  else if i< -59 then Ring.west (build cards menu 0 (6*k)) (i+59)
  else Loop.row b w i

theorem read (b : Bool) (w : List Bool) : row b w 220=b := by
  rw [row,if_neg (by decide),Loop.read]

theorem isolated (w : List Bool) (i : Int) : row false w i≠row true w i ↔ i=220 := by
  rw [row,row]
  split
  · simp;omega
  exact Loop.isolated w i

theorem captured (b : Bool) (w : List Bool) : Armed (row b w) := by
  let x := row b w
  have f : Eye.Edge (Fir.view x (-59)) false := by
    intro k l
    rw [Fir.view,show x=row b w from rfl,row,if_neg (by omega),Loop.row,if_pos (by omega),
      Loop.left,if_neg (by omega),show ((-59:Int)+(0+↑k)+59).toNat=k by omega]
  have q := Ring.settle (y:=supply cards menu 0) f (by
    intro i g
    rw [Fir.view,show x=row b w from rfl,row,if_pos (by omega),show (-59:Int)+i+59=i by omega])
  have m (z : Row) : Fir.view (Fir.view z (-59)) 59=z := by
    funext j
    rw [Fir.view,Fir.view,←Int.add_assoc]
    simp
  rw [drift,Fir.view_run,m,Fir.view,show (-59:Int)+279=220 by decide] at q
  rw [Armed,Ready,face,show openGroup menu 0=true by rfl,cold]
  exact q

theorem agrees (k : Nat) (b : Bool) (w : List Bool)
    (i : Int) (l : -↑(344+834444*k:Nat)≤i) : trial k b w i=row b w i := by
  rw [trial,if_neg (by omega),row]
  split
  · exact (Loop.westPins (pins cards menu 0 (6*k)) (i+59) (by omega) (by omega)).symm
  rfl

theorem finite (k : Nat) (b : Bool) (w : List Bool) (j : Nat) (l : j≤k) :
    seen (row b w) j=run (trial k b w) (834444*j) 220 :=
  (cone (agrees k b w) _ _ (by omega)).symm

theorem together (j : Nat) (l : j<6) :
    load cards menu j=load Send.cards (Send.menu none) j := by
  have c : take menu j=take (Send.menu none) j ∧
      lead cards menu j=lead Send.cards (Send.menu none) j ∧
      last cards menu j=last Send.cards (Send.menu none) j := by
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl,rfl⟩
  funext y
  rw [load,load,c.2.1,mid,mid,c.1,c.2.2]

theorem firstSix :
    build cards menu 0 6=build Send.cards (Send.menu none) 0 6 := by
  have e (i k : Nat) (l : i+k≤6) :
      build cards menu i k=build Send.cards (Send.menu none) i k := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih => rw [build,build,together i (by omega),ih _ (by omega)]
  exact e _ _ (by decide)

theorem first (b c : Bool) : seen (row b (Loop.east c)) 1=Loop.first (Loop.board b c) := by
  rw [finite 1 _ _ 1 (by decide),(Loop.finite _ _).1]
  have f : trial 1 b (Loop.east c)=Loop.trial 6 b c := by
    funext i
    rw [trial,Loop.trial,firstSix]
    rfl
  rw [f]

end Rule30.Penta.Toll.Swift.Hold.Boot.Cycle
