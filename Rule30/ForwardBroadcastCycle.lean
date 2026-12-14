import Rule30.ForwardBroadcastLocal

/-!
The third site and hence the two-target address reverse after one
or two visits on the initially empty registers. The entire update
also holds for arbitrary nonempty data. In that case the period-four
class always changes its address, while in the other class a stored
bit can disable the address change.
-/
namespace Rule30.ForwardBroadcast
open RingScan ForwardReach ForwardBalance ForwardSwitch
open ForwardWall (Through Edge flipSite earlier)

def Dates.compute (s : Dates) (mu : Bool) (w : Triple) : Triple :=
  let a := !(w.a ^^ s.signA)
  ⟨!a,w.b,(w.c ^^ s.signC) ^^ w.b ^^ ((mu ^^ s.toggle) && a) ^^ s.bias⟩

def state (b : Block) (x : Tape) (k : Nat) := load b (b.visits x k)
def select (b : Block) (x : Tape) (k : Nat) := address b (b.visits x k)
def stride (b : Block) := if b.power then 2 else 1

theorem Dates.computed (s : Dates) (mu : Bool) (v : Triple) :
    s.compute mu (s.written v)=s.finish mu v := by
  simp [compute,written,finish,Bool.xor_assoc]

theorem Dates.twice (s : Dates) (mu : Bool) (v : Triple) :
    s.finish mu (s.finish mu v)=⟨v.a,v.b,v.c ^^ mu⟩ := by
  simp only [finish]
  generalize s.toggle=t
  generalize s.bias=r
  obtain ⟨a,b,c⟩ := v
  cases t <;> cases mu <;> cases r <;> cases a <;> cases b <;> cases c <;> rfl

variable {b : Block} {x : Tape}

theorem next (h : Active b) (a : Through x b.base b.d) (k : Nat) :
    state b x (k+1)=(planFor b).finish b.power (state b x k) := by
  unfold state Block.visits
  rw [Place.advance]
  exact reload h (h.circuit.retain a _)

theorem two (h : Active b) (a : Through x b.base b.d) (k : Nat) :
    state b x (k+2)=⟨(state b x k).a,(state b x k).b,(state b x k).c ^^ b.power⟩ := by
  rw [next h a,next h a,Dates.twice]

theorem changing (h : Active b) (e : Edge b.base b.slot.f) (k : Nat) :
    (state b b.base (k+stride b)).c=(!(state b b.base k).c) := by
  have a : Through b.base b.base b.d := fun _ _ => rfl
  unfold stride
  cases g : b.power with
  | true => simp [two h a,g]
  | false =>
    change (state b b.base (k+1)).c=_
    induction k with
    | zero =>
      have j : state b b.base 0=load b b.base := by
        rw [state,Block.visits,Place.visit,Nat.mul_zero,steps]
      rw [next h a,j,←(operation h a).2.1]
      exact first_change h e g
    | succ k ih =>
      rw [two h a,g,ih,Bool.not_not,Bool.xor_false]

theorem changing_address (h : Active b) (e : Edge b.base b.slot.f) (k : Nat) :
    select b b.base (k+stride b)=(!select b b.base k) := by
  change ((state b b.base (k+stride b)).c ^^ (planFor b).swap)=
    (!((state b b.base k).c ^^ (planFor b).swap))
  rw [changing h e,Bool.not_xor]

theorem use (h : Active b) (a : Through x b.base b.d) (k : Nat) :
    let v := b.visits x (k+1)
    let w := result b (b.visits x k)
    state b x (k+1)=w ∧
    (b.view v (afterAt b)).targets=(b.view v (beforeAt b)).targets.toggle
      (w.c ^^ (planFor b).swap) := by
  have c := h.circuit.retain a k
  have j : b.visits x (k+1)=steps (b.visits x k) b.period := b.slot.advance _ _
  dsimp only [state]
  rw [j]
  exact ⟨(operation h c).2.2.1,transfer h c⟩

/-- The persistent logical program is B xor (A and toggle).
Changing B reverses it, reversing the increment applied to C. -/
def Dates.program (s : Dates) (v : Triple) := v.b ^^ (v.a && s.toggle)

theorem Dates.program_next (s : Dates) (mu : Bool) (v : Triple) :
    s.program (s.finish mu v)=s.program v ∧
    (s.finish mu v).c=(v.c ^^ s.program v ^^ s.toggle ^^ (mu && v.a) ^^ s.bias) := by
  simp only [program,finish]
  generalize s.toggle=t
  generalize s.bias=r
  obtain ⟨a,b,c⟩ := v
  cases t <;> cases mu <;> cases r <;> cases a <;> cases b <;> cases c <;> decide

theorem persistent (h : Active b) (a : Through x b.base b.d) (k : Nat) :
    (planFor b).program (state b x k)=(planFor b).program (load b x) := by
  induction k with
  | zero => rw [state,Block.visits,Place.visit,Nat.mul_zero,steps]
  | succ k ih => rw [next h a,(Dates.program_next _ _ _).1,ih]

end Rule30.ForwardBroadcast
