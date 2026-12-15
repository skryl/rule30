import Rule30.TwoFeedbackFiveAlarm

/-!
The choice between the two permutations is one physical site at
the start of a slot. The other 18 command bits shield the complete
unread tape even if that site is changed.
-/
namespace Rule30.Two.Feedback.Five
open Recurrent Control Packet Routing Routing.Op

private def short : Op := ⟨13,18,140453,10⟩

private theorem protected18 : short.Safe := by
  constructor <;> decide +kernel

private theorem valid (b : Bool) : (Dense.cmd (code b)).Safe := by
  apply Dense.shielded
  decide +revert +kernel

private def front (r : Row) : Row := fun i => r (i-1)

private theorem shifted (r : Row) (b : Bool) (j : Int) :
    short.turn (front r) j=(Dense.cmd (code b)).turn r j := by
  change run (fun i => r (i-1)) 13 (j+13-18)=run r 13 (j+13-19)
  rw [translate,show j+13-18-1=j+13-19 by omega]

theorem wire {x y : Row} {b : Bool} (a : LeftEq x (slot b y)) :
    x (-1)=b ∧ LeftEq (toggle x (-1)) (slot (!b) y) := by
  let t := Dense.load [code false,code false] y
  have g : LeftEq x ((Dense.cmd (code b)).load t) := a
  obtain ⟨p,k⟩ := readied (valid b) g
  have h : Has x (-19) 19 (code b) := p
  refine ⟨(h 18 (by decide)).symm.trans (by cases b <;> rfl),?_⟩
  have f : short.Present (front x) := by
    intro i hi
    change i<18 at hi
    change (140453:Nat).testBit i=x (-18+i-1)
    rw [show (-18:Int)+i-1= -19+i by omega]
    exact (Has.replace h (m:=18) (b:=140453) (by decide)
      (by cases b <;> decide) i hi)
  have e : LeftEq (front x) (front (toggle x (-1))) := by
    intro i hi
    rw [front,front,toggle,if_neg (by omega)]
  have z : (Dense.cmd (code (!b))).Present (toggle x (-1)) := by
    have m := changed h 18
    rw [show (-19 : Int)+↑(18:Nat)= -1 by decide,
      show code b ^^^ (1 <<< 18)=code (!b) by cases b <;> decide] at m
    exact m
  let o := Dense.cmd (code (!b))
  have m := ready (valid (!b)) t
  intro i hi
  apply recover (valid (!b)) (n:=(-i).toNat) z m.1 _ i (by omega) hi
  intro j _ hj
  have v := shield protected18 f e j hj
  rw [shifted x b,shifted _ (!b),k j hj] at v
  exact v.symm.trans (m.2 j hj).symm

variable {r y : Row} {b : Bool} {s : State} {w : List Bool}

theorem Live.command (a : Live r (b::w) y s) : r (-1)=b :=
  (wire (y:=load w y) (b:=b) a.base).1

theorem Live.reverse (a : Live r (b::w) y s) : Live (toggle r (-1)) ((!b)::w) y s := by
  refine ⟨(wire (y:=load w y) (b:=b) a.base).2,?_⟩
  intro i hi
  rw [toggle,if_neg (by omega)]
  exact a.data i hi

theorem distinct (w : List Bool) (d : Nat) (s : State) (i : Int) :
    seed (true::w) d s i ≠ seed (false::w) d s i ↔ i= -1 := by
  by_cases h : i<0
  · have a := (start (false::w) d s).reverse
    have z : toggle (seed (false::w) d s) (-1) i=seed (true::w) d s i :=
      (a.base i h).trans ((start (true::w) d s).base i h).symm
    rw [← z,toggle_one]
  rw [seed,seed,if_neg h,if_neg h]
  simp [show i≠ -1 by omega]

theorem single (w : List Bool) (s : State) (i : Int) :
    board (true::w) s i ≠ board (false::w) s i ↔
      i=6*↑(turns (w.length+1)+delay (w.length+1))-1 := by
  unfold board placed Wall.place
  rw [List.length_cons,List.length_cons,distinct]
  omega

end Rule30.Two.Feedback.Five
