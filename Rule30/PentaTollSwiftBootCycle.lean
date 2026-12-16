import Rule30.PentaTollSwiftBootLoopResult

/-! Repeat exactly the same six slots. The data contact is site 220
at multiples of 834444, including time zero. Three slots hold that
datum and three slots reset, without any phase bit carrying data. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Cycle
open Rule30.HiddenTile
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

def cards : Program := fun j =>
  if j%6=0 then ⟨.triple,false,true⟩ else ⟨.stop,false,false⟩
def menu : Menu := fun g => if g%2=0 then none else some false
def seen (x : Row) (k : Nat) := run x (834444*k) 220
def value (x : Row) (j : Nat) := if j%6<3 then seen x (j/6) else false
def frame (x : Row) (j : Nat) := run x (344+length*j)
def Armed (x : Row) := Ready (run x 344) cards menu 0 (false,x 220)

theorem again (i n : Nat) : cards (i+6*n)=cards i := by
  rw [cards,cards,show (i+6*n)%6=i%6 by omega]

theorem repeats (i n : Nat) : menu ((i+6*n)/3)=menu (i/3) := by
  rw [menu,menu,show (i+6*n)/3%2=i/3%2 by omega]

theorem periodic (i n : Nat) : supply cards menu (i+6*n)=supply cards menu i := by
  apply sameSupply (by omega)
  · intro j
    rw [show i+6*n+j=i+j+6*n by omega,again]
  intro j
  rw [show i+6*n+j=i+j+6*n by omega,repeats]

theorem chart (i n : Nat) : face cards menu (i+6*n)=face cards menu i := by
  rw [face,face,openGroup,openGroup,again,repeats,fresh,fresh,show (i+6*n)%3=i%3 by omega]

theorem step (x : Row) (j : Nat) :
    update (frame x j) cards menu j (false,value x j)=(false,value x (j+1)) := by
  have e : (cards j).next (false,value x j)=false := by
    rw [cards]
    split <;> simp [Card.next]
  rw [update,e]
  have g : take menu j=true ↔ j%6=5 := by
    simp only [take,openGroup,fresh,menu,Bool.and_eq_true,decide_eq_true_eq]
    split <;> simp <;> omega
  by_cases a : j%6=5
  · rw [if_pos (g.mpr a),value,if_pos (by omega),new,frame,←run_add,
      show 344+length*j+138730=834444*((j+1)/6) by unfold length;omega]
    rfl
  rw [if_neg (fun h=>a (g.mp h)),menu]
  split
  · rw [value,value,if_pos (by omega),if_pos (by omega),
      show (j+1)/6=j/6 by omega]
    rfl
  change (false,false)=(false,value x (j+1))
  rw [value,if_neg (by omega)]

variable {x : Row}

theorem live (e : Armed x) (j : Nat) :
    Ready (frame x j) cards menu j (false,value x j) := by
  induction j with
  | zero => exact e
  | succ j ih =>
    have f := (effect (p:=cards) (s:=menu) (j:=j) (a:=(false,value x j)) ih.installed).restored
    rw [step,frame,←run_add] at f
    rw [frame,Nat.mul_succ,←Nat.add_assoc]
    exact f

theorem register (e : Armed x) (j : Nat) : frame x j 4=value x j :=
  ((live e j).data 4 (by decide)).symm.trans (reads _ _ _)

theorem lamps (e : Armed x) (j : Nat) :
    lights (frame x j)=if j%6=0 then [seen x (j/6),seen x (j/6),seen x (j/6)]
      else [false,false,false] := by
  rw [(effect (p:=cards) (s:=menu) (j:=j) (a:=(false,value x j)) (live e j).installed).output]
  by_cases a : j%6=0
  · rw [cards,if_pos a,if_pos a,value,if_pos (by omega)]
    cases seen x (j/6) <;> rfl
  rw [cards,if_neg a,if_neg a]
  rfl

theorem erased (e : Armed x) (n : Nat) :
    Ready (run x (417566+834444*n)) cards menu 3 (false,false) := by
  have h := live e (3+6*n)
  rw [Ready,periodic,chart,value,if_neg (by omega),frame,
    show 344+length*(3+6*n)=417566+834444*n by unfold length;omega] at h
  exact h

theorem same {y : Row} (a : Armed x) (b : Armed y) (n m : Nat) (i : Int) (l : i<8) :
    run x (417566+834444*n) i=run y (417566+834444*m) i :=
  EyeLatch.agreement (erased a n) (erased b m) i l

theorem functioning (e : Armed x) (n : Nat) :
    lights (run x (344+834444*n))=[seen x n,seen x n,seen x n] ∧
    (∀r,r<3 → run x (344+834444*n+139074*r) 4=seen x n ∧
      run x (417566+834444*n+139074*r) 4=false) := by
  have t := lamps e (6*n)
  rw [if_pos (by omega),show 6*n/6=n by omega,frame,
    show 344+length*(6*n)=344+834444*n by unfold length;omega] at t
  refine ⟨t,?_⟩
  intro r l
  have a := register e (6*n+r)
  have b := register e (6*n+3+r)
  rw [value,if_pos (by omega),show (6*n+r)/6=n by omega,frame,
    show 344+length*(6*n+r)=344+834444*n+139074*r by unfold length;omega] at a
  rw [value,if_neg (by omega),frame,
    show 344+length*(6*n+3+r)=417566+834444*n+139074*r by unfold length;omega] at b
  exact ⟨a,b⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Cycle
