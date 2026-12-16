import Rule30.DoubleRelayRenewColumn
import Rule30.DoubleRelayBadgeJoin

/-! An actual site holds occupancy at each return. The controller
consumes the initial older word once. All subsequent suffixes
use the regenerated older word and no prior live labels. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.Renew
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

variable (s : Supply) (f : Route) (z : Bits)

def refresh (s : Supply) (k : Nat) : Supply :=
  ⟨Fresh.old s k,s.later,Fresh.old_length s k⟩

theorem oldShift (k j : Nat) :
    Fresh.old s (k+j)=Fresh.old (refresh s k) j := by
  cases j with
  | zero => simp [Fresh.old,refresh]
  | succ j => simp [Fresh.old,refresh]

theorem sync (k p : Nat) :
    Badge.tail (book s f).program (Dial.atTurn s k p)=
      Badge.tail (book (refresh s k) f).program p := by
  funext j
  have e : (phases s.later*k+(p+j))%phases s.later=(p+j)%phases s.later := by
    rw [Nat.add_comm,Nat.add_mul_mod_self_left]
  have h : (refresh s k).later=s.later := rfl
  have same : move s.later f (phases s.later*k+(p+j))=move s.later f (p+j) := by
    funext q;simp only [move,e]
  simp only [Badge.tail,Badge.Book.program,book,page,Dial.atTurn,h,Nat.add_assoc,same,
    Nat.mul_add_div (Dial.pos s),oldShift,e]

theorem contact (i : Nat) :
    run (input s f z) (Badge.atStep i) (-300)=false ↔ CTS.halted (source s f z i) := by
  rw [input,Badge.Book.contact,faithful]

theorem gate (k p : Nat) (l : p<phases s.later) :
    let i := Dial.atTurn s k p
    run (input s f z) (Badge.atStep i) (-300)=false ↔ spin f z k=none := by
  dsimp only
  rw [contact]
  exact empty _ _ _ _ _ l

def stored (s : Supply) (f : Route) (z : Bits) (k : Nat) :=
  run (input s f z) (Badge.atStep (phases s.later*k))

def holding (b : Bool) : Option Bits := if b then some both else none

theorem stateAt (k : Nat) (b : Bool) (h : spin f z k=holding b) :
    (book s f).state (pack z) (phases s.later*k)=Badge.occupied b := by
  rw [beginRound,h];cases b <;> rfl

theorem twoWay (k : Nat) (b : Bool) (h : spin f z k=holding b) :
    let x := stored s f z k
    (∀ j,KillPin.toggle x j≠x j ↔ j= -303) ∧
      x (-303)=b ∧ run (KillPin.toggle x) 2 (-301)=(!b) := by
  have u := Badge.trigger ((book s f).execute (pack z)) (stateAt s f z k b h)
  exact ⟨KillPin.one _,u.1,u.2.1⟩

def flipAt (s : Supply) (f : Route) (z : Bits) (k : Nat) :=
  Badge.spliceAt (input s f z) (phases s.later*k)

theorem fullChange (k : Nat) (b : Bool) (h : spin f z k=holding b) :
    Badge.Book.Changed (flipAt s f z k) (book s f) (pack z) (phases s.later*k)
      (book (refresh s k) f) (Badge.occupied (!b)) 0 := by
  have e := stateAt s f z k b h
  exact Badge.Book.selectOccupancy (x:=pack z) (y:=Badge.occupied (!b)) (v:=b)
    (sync s f k 0) e rfl

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.Renew
