import Rule30.DoubleTapeThreeTandem
import Rule30.TwoFiveTandemBit

/-!
Interventions in either written word preserve the future command
schedule. For X = 1 and both borrows enabled, a change in any
digit of either word suppresses the second terminal borrow.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three
open Two.Feedback
open Five.PairLatch (terminal value exact_borrow)
open Five.Tandem
set_option Elab.async false

namespace Loop

def tailTicks (p : Loop) := 13*p.pad+573+(404+Glide.drift p.legs)
def tailCells (p : Loop) := 19*p.pad+633+(404+Glide.span p.legs)

theorem close {x y : Row} {p : Loop} {s : Five.State}
    (h : Five.Held x (Control.Dense.load (rim p.pad).tape (p.rest y)) s) :
    let z := Five.Guarded.after x p.tailTicks p.tailCells
    Down z y ∧ Mode z (p.decode s) := by
  have r := (rim p.pad).run h
  have b := Cards.decode (f:=p.route) (y:=Glide.make p.legs 0 y) r
  have z := Glide.send (n:=p.legs) (k:=0) (y:=y) b.1 b.2
  dsimp only at z
  rw [Cards.recurrent_after,Five.Guarded.after_after,Five.Guarded.after_after,
    show (rim p.pad).tape.length=p.pad from rim_cost _,
    route,rim_back,prev,←Nat.add_assoc (13*p.pad) 573,←Nat.add_assoc (19*p.pad) 633] at z
  exact z

end Loop
namespace Tandem

theorem balance (p : Tandem) :
    tick p.bits.length+p.loop.tailTicks=p.op.period ∧
    origin p.bits.length+p.loop.tailTicks-p.loop.tailCells=0 := by
  have a := p.loop.lengths.2.2
  rw [Loop.padded,Five.Device.cost_seq,Loop.rim_cost,p.cost] at a
  rw [tick,origin,Loop.tailTicks,Loop.tailCells,op,Op.period]
  omega

def date (i : Nat) (first : Bool) := tick i+if first then 3 else 4
def site (i : Nat) (first : Bool) := origin i+if first then 2 else 3
def change (x : Row) (i : Nat) (first : Bool) :=
  Recurrent.toggle (run x (date i first)) (site i first)
def edited (p : Tandem) (x : Row) (i : Nat) (first : Bool) :=
  run (change x i first) (p.op.period-date i first)

theorem one (x : Row) (i : Nat) (first : Bool) (j : Int) :
    change x i first j≠run x (date i first) j ↔ j=site i first := Recurrent.toggle_one _ _ _

theorem moved (x : Row) (i : Nat) (first : Bool) :
    Five.Tandem.flip (attend x i) first=
      fun j => run (change x i first) first.toNat (j-(-origin i)) := by
  have e (t : Nat) (a : Int) :
      Recurrent.toggle (run (attend x i) t) a=
        fun j => Recurrent.toggle (run x (tick i+t)) (origin i+a) (j-(-origin i)) := by
    funext j
    rw [Recurrent.toggle,Recurrent.toggle,position]
    simp only [show j- -origin i=origin i+j by omega,show (origin i+j=origin i+a)=(j=a) by apply propext;omega]
  funext j
  cases first
  · rw [Five.Tandem.flip,if_neg (by decide : ¬false=true),e]
    rfl
  rw [Five.Tandem.flip,if_pos rfl,e,Recurrent.translate]
  rfl

theorem composed (p : Tandem) (x : Row) (i n : Nat) (first : Bool) (len : p.bits.length=i+1+n) :
    Five.Guarded.after (Recurrent.frame (resume (attend x i) first) (5*n))
      p.loop.tailTicks p.loop.tailCells=p.edited x i first := by
  have a := p.balance
  rw [len] at a
  funext j
  rw [Five.Guarded.after,shift,Ruler.frame]
  unfold Recurrent.frame Five.Tandem.resume
  rw [Recurrent.translate,←Rule30.run_add,Recurrent.translate,←Rule30.run_add,
    moved,Recurrent.translate,←Rule30.run_add,edited]
  congr 1 <;> cases first <;> simp only [origin,date,tick,Bool.toNat_true,Bool.toNat_false,
    if_true,Bool.false_eq_true,if_false] at * <;> omega

variable {x y : Row} {p : Tandem} {q : State} {u v : List Bool} {d : Bool}

theorem flip (l : Down x (p.loop.make y)) (h : Mode x q)
    (e : p.bits=u++(d::v)) (z : run x (tick u.length+3) (origin u.length+2)=false)
    (first : Bool) :
    let i := u.length
    let c := attend x i 7
    let a := p.edited x i first
    run (change x i first) first.toNat (origin i+3)=(!c) ∧
    Five.Tandem.Active (resume (attend x i) first) (p.saved y) v false (result first c) ∧
    Down a y ∧ Mode a (p.route false (terminal (subtract v false) (result first c))) := by
  have f := loaded l h
  rw [e] at f
  rw [←position,attend] at z
  have t := f.suffix.flip z first
  rw [←f.suffix.start.2,←show attend x u.length=
      Recurrent.frame (Borrow.start x) (5*u.length) by rfl] at t
  rw [moved] at t
  dsimp only at t
  rw [show (3:Int)- -origin u.length=origin u.length+3 by omega] at t
  have g := Loop.close (p:=p.loop) t.2.register
  dsimp only at g
  rw [composed _ _ _ _ _ (by rw [e,List.length_append,List.length_cons];omega),
    show p.loop.decode=p.decode by rfl,observe,exact_borrow v false,Bool.false_and] at g
  exact ⟨t.1,t.2,g⟩

theorem single (l : Down x (p.loop.make y)) (h : Mode x q)
    (e : p.bits=u++(d::v)) (a : value p.bits=(p.first q).toNat)
    (c : p.second q=true) (first : Bool) :
    let i := u.length
    let t := p.edited x i first
    run x (tick i+3) (origin i+2)=false ∧ run x (tick i+4) (origin i+3)=true ∧
    run (change x i first) first.toNat (origin i+3)=false ∧
    Down t y ∧ Mode t (p.route false false) := by
  have b := (zero_first p.bits (p.first q) (by rw [e,List.length_append,List.length_cons];omega)).2 a
  rw [e,subtract_append,subtract,zero_append] at b
  have w := loaded l h
  rw [e] at w
  have v := w.suffix
  have z : run x (tick u.length+3) (origin u.length+2)=false := by
    rw [←position,attend,(Five.Tandem.digit v.first).2.1]
    have k := b.2
    rw [value] at k
    cases eq : d ^^ terminal u (p.first q)
    · rfl
    rw [eq,Bool.toNat_true] at k
    omega
  have high : attend x u.length 7=true := by
    rw [attend,v.start.2,exact_borrow,c,b.1]
    rfl
  have s : run x (tick u.length+4) (origin u.length+3)=true := by
    rw [←position]
    rw [←position] at z
    rw [attend] at z high ⊢
    rw [(Five.Tandem.digit v.first).2.2.2.2,z,←v.start.2,high]
    rfl
  have g := p.flip l h e z first
  dsimp only at g
  rw [high,show result first true=false by cases first <;> rfl] at g
  have r := g.2.2
  rw [exact_borrow,Bool.false_and] at r
  exact ⟨z,s,g.1,r⟩

end Tandem
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three
