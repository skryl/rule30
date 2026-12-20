import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteTallyFlow

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The entire operand array is an array of independent raw sites
at tick eight. An individual site remains available for an
unbounded number of later twelve-tick visits. Assignment here
means comparison with a separate orbit.
-/

namespace Field.Write.Tally
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k : Nat} {b c d sub : Bool}


def edit (a : Bits) (j : Nat) (b : Bool) : Bits := fun r => if r=j then b else a r
def date (r : Nat) := 12*r+8
def ray (j : Nat) := port j+31

variable (m a : Bits) (c : Bool)

theorem data (l : k≤index m a c j) :
    steps (board m a c) (date k) (ray j)=(!a j) := by
  obtain ⟨v,d⟩ := pending m a c l
  rw [date,steps_add]
  exact pin (by unfold port;omega) v d

theorem same (j : Nat) (b : Bool) :
    ∀r<port j,board m a c r=board m (edit a j b) c r := by
  intro r l
  unfold port at l
  rw [board,board,Rec.concat,Rec.concat]
  split
  · rfl
  rw [rules,rules,edit,if_neg (by omega)]

theorem later (j : Nat) (b : Bool) : rules m (edit a j b) (j+1)=rules m a (j+1) := by
  funext r
  rw [rules,rules,edit,if_neg (by omega)]

theorem rewrite (l : k≤index m a c j) (b : Bool) :
    steps (board m (edit a j b) c) (date k)=
    RingScan.replace (steps (board m a c) (date k)) (ray j) (!b) := by
  obtain ⟨v,d⟩ := pending m a c l
  have e := same m a c j b
  have g := Machine.Fixed.localState (by unfold port;omega) (carried m a c j) e
  rw [show index m a c j=k+(index m a c j-k) by omega] at g
  have f := g.pulses.split.1.stock (literal m (edit a j b) c j)
    (ready _ _ (stable m (edit a j b) (j+1)))
  rw [later m a j b,show edit a j b j=b by simp [edit]] at f
  rw [date,steps_add,steps_add]
  exact pair (d:=a j) (b:=b) (by unfold port;omega) v (Machine.Fixed.tickSame e _) d f

theorem single (j : Nat) (b : Bool) :
    steps (board m (edit a j b) c) 8=
    RingScan.replace (steps (board m a c) 8) (ray j) (!b) :=
  rewrite m a c (k:=0) (Nat.zero_le _) b

def install (u : Bits) (j : Nat) : Bits := fun r => if r<j then u r else a r

theorem off (u : Bits) (r : Nat) (l : ∀j,r≠ray j) :
    steps (board m u c) 8 r=steps (board m a c) 8 r := by
  have e : ∀j,steps (board m (install a u j) c) 8 r=steps (board m a c) 8 r := by
    intro j
    induction j with
    | zero => rw [show install a u 0=a by funext p;simp [install]]
    | succ j ih =>
      have f : install a u (j+1)=edit (install a u j) j (u j) := by
        funext p
        by_cases d : p=j
        · subst p;simp [install,edit]
        simp [install,edit,d,show p<j+1 ↔ p<j by omega]
      rw [f,single,RingScan.replace,if_neg (l j),ih]
  have g : ∀v<r+1,board m u c v=board m (install a u (r+1)) c v := by
    intro v h
    rw [board,board,Rec.concat,Rec.concat]
    split
    · rfl
    rw [rules,rules,install,if_pos (by omega)]
  exact (Machine.Fixed.tickSame g 8 r (by omega)).trans (e _)

theorem array (u : Bits) (r : Nat) :
    steps (board m u c) 8 r≠steps (board m a c) 8 r ↔
      ∃j,r=ray j ∧ u j≠a j := by
  by_cases h : ∃j,r=ray j
  · obtain ⟨j,rfl⟩ := h
    have b (v : Bits) : steps (board m v c) 8 (ray j)=(!v j) :=
      data m v c (k:=0) (Nat.zero_le _)
    rw [b,b]
    constructor
    · intro t
      exact ⟨j,rfl,fun e => t (by rw [e])⟩
    rintro ⟨i,e,g⟩
    rw [show j=i by unfold ray port at e;omega]
    simpa using g
  have d : ∀j,r≠ray j := fun j l => h ⟨j,l⟩
  rw [off m a c u r d]
  exact ⟨fun g => False.elim (g rfl),fun ⟨j,e,_⟩ => False.elim (d j e)⟩

end Field.Write.Tally

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
