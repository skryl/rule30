import Rule30.DoubleTapeThreeBorrow
import Rule30.TwoFivePairBit

/-!
A physical intervention after a difference bit has been written.
For every zero digit it complements the borrow at the following
digit while retaining the label. All higher operand bits and the
whole continuation remain in force. The changed classification
returns at the original, common date.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Borrow
open Two.Feedback
open Five.PairLatch
open Recurrent (toggle)
set_option Elab.async false

def tailTicks (p : Borrow) :=
  13*p.loop.pad+573+(404+Glide.drift p.loop.legs)
def tailCells (p : Borrow) :=
  19*p.loop.pad+633+(404+Glide.span p.loop.legs)

theorem balance (p : Borrow) :
    tick p.bits.length+p.tailTicks=p.op.period ∧
    origin p.bits.length+p.tailTicks-p.tailCells=0 := by
  have a := p.loop.lengths.2.2
  rw [Loop.padded,Five.Device.cost_seq,Loop.rim_cost,p.cost] at a
  rw [tick,origin,tailTicks,tailCells,op,Op.period]
  omega

theorem close {x y : Row} {p : Borrow} {s : Five.State}
    (h : Five.Held x (p.saved y) s) :
    let z := Five.Guarded.after x p.tailTicks p.tailCells
    Down z y ∧ Mode z (p.decode s) := by
  have r := (Loop.rim p.loop.pad).run h
  have b := Cards.decode (f:=p.loop.route) (y:=Glide.make p.loop.legs 0 y) r
  have z := Glide.send (n:=p.loop.legs) (k:=0) (y:=y) b.1 b.2
  dsimp only at z
  rw [Cards.recurrent_after,Five.Guarded.after_after,Five.Guarded.after_after,
    show (Loop.rim p.loop.pad).tape.length=p.loop.pad from Loop.rim_cost _,
    Loop.route,Loop.rim_back,Loop.prev,←Nat.add_assoc (13*p.loop.pad) 573,←Nat.add_assoc (19*p.loop.pad) 633] at z
  exact z

def date (i : Nat) := tick i+4
def change (x : Row) (i : Nat) := toggle (run x (date i)) (origin i+1)
def edited (p : Borrow) (x : Row) (i : Nat) := run (change x i) (p.op.period-date i)

theorem one (x : Row) (i : Nat) (j : Int) :
    change x i j≠run x (date i) j ↔ j=origin i+1 := Recurrent.toggle_one _ _ _

theorem moved (x : Row) (i : Nat) :
    Five.PairLatch.resume (attend x i)=fun j => run (change x i) 48 (j-(-origin (i+1))) := by
  have e : Five.PairLatch.flip (attend x i)=fun j => change x i (j-(-origin i)) := by
    funext j
    rw [Five.PairLatch.flip,change,toggle,toggle,date,position]
    simp only [show j- -origin i=origin i+j by omega,
      show (origin i+j=origin i+1)=(j=1) by apply propext;omega]
  funext j
  rw [Five.PairLatch.resume,e,Recurrent.translate,show j-24- -origin i=j- -origin (i+1) by unfold origin;omega]

theorem composed (p : Borrow) (x : Row) (i n : Nat) (len : p.bits.length=i+1+n) :
    Five.Guarded.after (Recurrent.frame (Five.PairLatch.resume (attend x i)) (4*n)) p.tailTicks p.tailCells=
      p.edited x i := by
  have a := p.balance
  rw [len] at a
  funext j
  rw [Five.Guarded.after,shift,Ruler.frame,moved]
  unfold Recurrent.frame
  rw [Recurrent.translate,
    ←Rule30.run_add,Recurrent.translate,←Rule30.run_add,edited]
  congr 1 <;> simp only [origin,date,tick] at * <;> omega

variable {x y : Row} {p : Borrow} {q : Bool} {u v : List Bool}

theorem flip (l : Down x (p.loop.make y)) (h : Mode x (pc q))
    (e : p.bits=u++(false::v)) :
    let i := u.length
    let b := borrow x i
    let z := p.edited x i
    run x (date i) (origin i+1)=b ∧
    Five.PairLatch.Active (Five.PairLatch.resume (attend x i)) (p.saved y) v q (!b) ∧
    Down z y ∧ Mode z (p.route q (terminal v (!b))) := by
  have r := loaded l h
  rw [e] at r
  have a := suffix r
  have f : borrow x u.length=terminal u (p.enable q) := by
    rw [borrow,attend,a.start,Bool.not_not]
  have g := a.flip
  rw [←f,←show attend x u.length=Recurrent.frame (start x) (4*u.length) by rfl] at g
  have t := close g.register
  dsimp only at t
  rw [composed _ _ _ _ (by rw [e,List.length_append,List.length_cons];omega),observe] at t
  have w := ((p.send l h).1.digit u false v e).2.2.1
  rw [Bool.false_xor] at w
  exact ⟨w,g,t⟩

theorem zero (l : Down x (p.loop.make y)) (h : Mode x (pc q))
    (e : p.bits=u++(false::v)) (z : p.amount=0) :
    let r := p.edited x u.length
    Down r y ∧ Mode r (p.route q (!p.enable q)) := by
  have a := loaded l h
  rw [e] at a
  have b : borrow x u.length=terminal u (p.enable q) := by
    rw [borrow,attend,(suffix a).start,Bool.not_not]
  have split (u w : List Bool) : value (u++w)=0 → value u=0 ∧ value w=0 := by
    induction u with
    | nil => simp [value]
    | cons d u ih =>
      rw [List.cons_append,value,value]
      intro r
      have z := ih (by omega)
      omega
  rw [amount,e] at z
  obtain ⟨lo,hi⟩ := split _ _ z
  rw [value] at hi
  have f := (p.flip l h e).2.2
  rw [b,exact_borrow,exact_borrow,lo,show value v=0 by omega] at f
  simpa using f

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Borrow
