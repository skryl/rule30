import Rule30.ForwardLanesPair

/-!
A alternates. The second command may also alternate. Their effects
combine on C, which for the original finite seed always changes in
either one or two visits. Thus the destination of the next D/E write
keeps changing at every station.
-/
namespace Rule30.ForwardLanes
open RingScan ForwardReach ForwardBalance ForwardSwitch
open ForwardWall (Through Edge)

def state (b : Block) (x : Tape) (k : Nat) := take (load b (b.visits x k))
def one (b : Block) (x : Tape) (k : Nat) :=
  (dates b).main (state b x k).a
def two (b : Block) (x : Tape) (k : Nat) :=
  (dates b).other b.power (state b x k).a (state b x k).b
def select (b : Block) (x : Tape) (k : Nat) := address b (b.visits x k)
def stride (b : Block) := if b.power then 2 else 1

theorem Schedule.twice (s : Schedule) (mu : Bool) (v : Triple) :
    s.act mu (s.act mu v)=⟨v.a,v.b,v.c ^^ mu⟩ := by
  simp only [act,main,other,mix]
  generalize s.left=l
  generalize s.right=r
  generalize s.flip=f
  obtain ⟨a,b,c⟩ := v
  cases l <;> cases r <;> cases f <;> cases mu <;> cases a <;> cases b <;> cases c <;> rfl

theorem Schedule.right_step (s : Schedule) (mu : Bool) (v : Triple) :
    let w := s.act mu v
    s.other mu w.a w.b=(s.other mu v.a v.b ^^ !mu) := by
  simp only [act,other,mix]
  generalize s.right=r
  generalize s.flip=f
  obtain ⟨a,b,c⟩ := v
  cases r <;> cases f <;> cases mu <;> cases a <;> cases b <;> rfl

variable {b : Block} {x : Tape}

theorem next (h : Active b) (a : Through x b.base b.d) (k : Nat) :
    state b x (k+1)=(dates b).act b.power (state b x k) := by
  unfold state Block.visits
  rw [Place.advance]
  exact reload h (h.circuit.retain a _)

theorem commands (h : Active b) (a : Through x b.base b.d) (k : Nat) :
    one b x (k+1)=(!one b x k) ∧ two b x (k+1)=(two b x k ^^ !b.power) := by
  unfold one two
  rw [next h a]
  exact ⟨Bool.not_xor _ _, Schedule.right_step _ _ _⟩

theorem twice (h : Active b) (a : Through x b.base b.d) (k : Nat) :
    state b x (k+2)=⟨(state b x k).a,(state b x k).b,(state b x k).c ^^ b.power⟩ := by
  rw [next h a,next h a,Schedule.twice]

theorem changing (h : Active b) (e : Edge b.base b.slot.f) (k : Nat) :
    (state b b.base (k+stride b)).c=(!(state b b.base k).c) := by
  have a : Through b.base b.base b.d := fun _ _ => rfl
  unfold stride
  cases g : b.power with
  | true => simp [twice h a,g]
  | false =>
    change (state b b.base (k+1)).c=_
    induction k with
    | zero =>
      have j : state b b.base 0=take (load b b.base) := by
        rw [state,Block.visits,Place.visit,Nat.mul_zero,steps]
      rw [next h a,j,←(operation h a).2.2.1.2.2.2.2.1]
      exact first_change h e g
    | succ k ih =>
      rw [twice h a,g,ih,Bool.not_not,Bool.xor_false]

theorem changing_address (h : Active b) (e : Edge b.base b.slot.f) (k : Nat) :
    select b b.base (k+stride b)=(!select b b.base k) := by
  change ((state b b.base (k+stride b)).c ^^ (dates b).swap)=
    (!((state b b.base k).c ^^ (dates b).swap))
  rw [changing h e,Bool.not_xor]

end Rule30.ForwardLanes
