import Rule30.DoubleTapeThreePick
import Rule30.DoubleTapeThreeBorrowEdit
import Rule30.TwoFivePickBit

/-!
A single late change of a written zero-digit result selects that
bank and complements the actual local subtraction signal. The higher
bits, decoder and complete next command still run at the same dates.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Pick
open Two.Feedback
open Five.Pick
open Borrow (pc attend)
set_option Elab.async false

def tailTicks (p : Pick) :=
  13*p.loop.pad+573+(404+Glide.drift p.loop.legs)
def tailCells (p : Pick) :=
  19*p.loop.pad+633+(404+Glide.span p.loop.legs)

theorem balance (p : Pick) :
    Borrow.tick (2*p.bits.length)+p.tailTicks=p.op.period ∧
    Borrow.origin (2*p.bits.length)+p.tailTicks-p.tailCells=0 := by
  have a := p.loop.lengths.2.2
  rw [Loop.padded,Five.Device.cost_seq,Loop.rim_cost,p.cost] at a
  rw [Borrow.tick,Borrow.origin,tailTicks,tailCells,op,Op.period]
  omega

theorem close {x y : Row} {p : Pick} {s : Five.State}
    (h : Five.Held x (p.saved y) s) :
    let z := Five.Guarded.after x p.tailTicks p.tailCells
    Down z y ∧ Mode z (p.decode s) := by
  have r := (Loop.rim p.loop.pad).run h
  have b := Cards.decode (f:=p.loop.route) (y:=Glide.make p.loop.legs 0 y) r
  have z := Glide.send (n:=p.loop.legs) (k:=0) (y:=y) b.1 b.2
  dsimp only at z
  rw [Cards.recurrent_after,Five.Guarded.after_after,Five.Guarded.after_after,
    show (Loop.rim p.loop.pad).tape.length=p.loop.pad from Loop.rim_cost _,
    Loop.route,Loop.rim_back,Loop.prev,←Nat.add_assoc (13*p.loop.pad) 573,
    ←Nat.add_assoc (19*p.loop.pad) 633] at z
  exact z

def edited (p : Pick) (x : Row) (i : Nat) (r : Bool) :=
  run (Borrow.change x (slot i r)) (p.op.period-Borrow.date (slot i r))

def resume (x : Row) (i : Nat) (r : Bool) :=
  Recurrent.frame (Five.Pick.resume (attend x (slot i r))) (Five.Pick.remaining r)

theorem composed (p : Pick) (x : Row) (i n : Nat) (r : Bool) (len : p.bits.length=i+1+n) :
    Five.Guarded.after (Recurrent.frame (resume x i r) (8*n)) p.tailTicks p.tailCells=
      p.edited x i r := by
  have a := p.balance
  rw [len] at a
  have moved : Five.Pick.resume (attend x (slot i r))=
      fun j => run (Borrow.change x (slot i r)) 48 (j-(-Borrow.origin (slot i r+1))) :=
    Borrow.moved _ _
  funext j
  rw [Five.Guarded.after,shift,Ruler.frame,resume,←Recurrent.frame_add,moved]
  unfold Recurrent.frame
  rw [Recurrent.translate,←Rule30.run_add,Recurrent.translate,←Rule30.run_add,edited]
  congr 1 <;> cases r <;>
    simp only [Borrow.origin,Borrow.date,Borrow.tick,slot,Five.Pick.remaining,Bool.not_false,Bool.not_true,
      Bool.toNat_true,Bool.toNat_false] at * <;> omega

variable {x y : Row} {p : Pick} {q r : Bool} {u v : Word} {d : Digit}

theorem flip (l : Down x (p.loop.make y)) (h : Mode x (pc q))
    (e : p.bits=u++(d::v)) (hd : Five.Pick.bit d r=false) :
    let i := u.length
    let j := slot i r
    let b := spend r q (borrow x i)
    let z := p.edited x i r
    run x (Borrow.date j) (Borrow.origin j+1)=b ∧
    Five.Pick.Active (resume x i r) (p.saved y) v r (!b) ∧
    Down z y ∧ Mode z (p.route r (terminal v r (!b))) := by
  have a := loaded l h
  rw [e] at a
  have f : borrow x u.length=terminal u q (p.enable q) := by
    rw [borrow,front,a.suffix.start.2]
  have g := a.suffix.flip hd
  rw [←f,←here] at g
  have t := close g.register
  dsimp only at t
  rw [←show resume x u.length r=Recurrent.frame
        (Five.Pick.resume (attend x (slot u.length r))) (Five.Pick.remaining r) by rfl,
      composed _ _ _ _ _ (by rw [e,List.length_append,List.length_cons];omega),observe] at t
  have w := ((p.send l h).1.digit u d v e r).2.2.2.2
  rw [hd,Bool.false_xor] at w
  exact ⟨w,g,t⟩

theorem selected (l : Down x (p.loop.make y)) (h : Mode x (pc q))
    (e : p.bits=u++(d::v)) (z : p.amount q=0) :
    let a := p.edited x u.length q
    Down a y ∧ Mode a (p.route q (!p.enable q)) := by
  have split (u w : Word) : value (u++w) q=0 → value u q=0 ∧ value w q=0 := by
    induction u with
    | nil => simp [value]
    | cons d u ih =>
      rw [List.cons_append,value,value]
      intro r
      have c := ih (by omega)
      omega
  rw [amount,e] at z
  obtain ⟨lo,hi⟩ := split _ _ z
  rw [value] at hi
  have hd : Five.Pick.bit d q=false := by
    cases hh : Five.Pick.bit d q
    · rfl
    rw [hh,Bool.toNat_true] at hi
    omega
  have a := loaded l h
  rw [e] at a
  have b : borrow x u.length=terminal u q (p.enable q) := by rw [borrow,front,a.suffix.start.2]
  have f := (p.flip l h e hd).2.2
  rw [b,exact_borrow,exact_borrow,lo,show value v q=0 by omega] at f
  simpa [spend] using f

theorem unselected (l : Down x (p.loop.make y)) (h : Mode x (pc q))
    (e : p.bits=u++(d::v)) (hd : Five.Pick.bit d (!q)=false) :
    let a := p.edited x u.length (!q)
    Five.Pick.Active (resume x u.length (!q)) (p.saved y) v (!q) true ∧
    Down a y ∧ Mode a (p.route (!q) (decide (value v (!q)=0))) := by
  have f := (p.flip l h e hd).2
  rw [show spend (!q) q (borrow x u.length)=false by cases q <;> rfl,exact_borrow] at f
  exact f

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Pick
