import Rule30.TwoRenewBinaryNext
import Rule30.TwoRenewSignPacket

/-!
The renewal comparator drives ordinary unshifted signed Y, then
its new zero signal controls ordinary signed X. At every tick there
is at most one stationary report, giving the second zero decision.
-/
namespace Rule30.Two.Renewal.Binary
open Feedback.Five Feedback Recurrent Control
open Sign (Query)

def deck (q : Query) (a : Operand) : Deck := ⟨q.program,4,follow a⟩
def install (q : Query) (x y : Operand) := (deck q x).input y.low y.high

theorem valid_pair (q : Query) (x : Operand) : (deck q x).Valid (!q.accept) := by
  have e : q.program.action 4=0 ∨ q.program.action 4=4 := by
    rw [Sign.Query.program,Compare.search,Compare.result]
    cases Compare.passed _ _ _ _ <;> decide
  change q.program.action 4=sign (!decide (q.program.action 4=0))
  rcases e with t|t <;> rw [t] <;> rfl

theorem length_pair (q : Query) (x y : Operand) :
    (deck q x).size y.high.length=
      2049*(Compare.turns q.b+7*(x.high.length+y.high.length)+130) := by
  rw [((deck q x).budget y.low y.high).2.2]
  simp only [deck,Sign.Query.program,Compare.length,cost_follow]
  omega

theorem whole (q : Query) (x y : Operand) (t : Nat) :
    detector.fires (run ((install q x y).row []) t) ↔
      t=13*(2049*(Compare.turns q.b+7*(x.high.length+y.high.length)+130))+4 ∧
      ¬q.halts ∧ y.num≤1 ∧ x.num≤1 := by
  have f := (valid_pair q x).report y.low y.high t
  have e : (deck q x).date y.high.length=13*(deck q x).size y.high.length+4 := rfl
  rw [e,length_pair,show (deck q x).post=follow x from rfl,follows] at f
  rw [install,f,select,decide_eq_true_eq,result,←q.accepted]
  unfold Operand.num
  cases q.accept <;> simp <;> omega

def bank (p : Deck) (d : Bool) (w : Word) :=
  frame (frame (p.seed d w) (p.turn w.length)) 2

def rerouted (p : Deck) (d : Bool) (w : Word) (i : Nat) :=
  frame (p.restored d w i) 2

def contact (p : Deck) (k : Nat) := 13*(p.turn k+2)
def locate (p : Deck) (k : Nat) : Int := p.origin k-6*↑(p.turn k+2)

theorem bank_site (p : Deck) (d : Bool) (w : Word) (j : Int) :
    bank p d w j=run ((p.input d w).row []) (contact p w.length) (locate p w.length+j) := by
  rw [p.installed,bank,←frame_add]
  unfold Deck.board Handoff.board Wall.place frame contact locate Deck.origin
  rw [translate]
  apply congrArg
  unfold Deck.size
  omega

theorem rerouted_site (p : Deck) (d : Bool) (w : Word) (i : Nat) (h : i<w.length) (j : Int) :
    rerouted p d w i j=run (p.edited d w i) (contact p w.length-p.tick i) (locate p w.length+j) := by
  rw [p.shift]
  unfold rerouted Deck.restored Handoff.arrival frame Handoff.board Wall.place locate contact
  rw [translate,←run_add,translate]
  rw [show 13*p.turn w.length-p.tick i+13*2=13*(p.turn w.length+2)-p.tick i by
    unfold Deck.turn Deck.tick Deck.turnAt;omega]
  apply congrArg
  unfold Deck.origin Deck.size
  omega

theorem pair (q : Query) (x y : Operand) :
    let p := deck q x
    let a := p.port y.low y.high
    let b := bank p y.low y.high
    Reads y a (!q.accept) ∧ Reads x b (zero a y.high.length) := by
  have t := (valid_pair q x).active y.low y.high
  obtain ⟨r,e,g,_⟩ := t.read
  dsimp only
  refine ⟨⟨r,e,g⟩,?_⟩
  rw [t.probe.1]
  exact second ((valid_pair q x).end_live y.low y.high)

end Rule30.Two.Renewal.Binary
