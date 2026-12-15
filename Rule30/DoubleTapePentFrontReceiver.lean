import Rule30.DoubleTapePentFrontTrain

/-!
A reusable receiver at the far side of an arbitrary gap. A certificate
for the first eighteen sites gives an identical lower continuation
under either value of the last site, including a physical intervention.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Front
open Two.Feedback Control Routing.Op Rule30.Packet
set_option Elab.async false

structure Receiver where
  code : Bool → Nat
  rest : List Nat
  protect : (Contact.short (code false)).Safe
  safe : ∀ b, ((code b)::rest).all Dense.safe=true
  agree : ∀ b, Rule30.Packet.agree 18 (code false) (code b)=true
  high : ∀ b, (code b).testBit 18=b

namespace Receiver

def codes (p : Receiver) (b : Bool) := p.code b::p.rest
def pending (p : Receiver) (d : Bool) (y : Row) :=
  Rewrite.load d (Dense.load (p.codes false) y)
def make (p : Receiver) (k : Nat) (d : Bool) (y : Row) :=
  source ((Rewrite.spacer (distance k 0)).load (p.pending d y))
def cell (k : Nat) : Cell := ⟨k,0,false⟩

variable {p : Receiver} {x y z : Row} {s t : State} {d b : Bool} {n k : Nat}

private theorem valid (p : Receiver) (b : Bool) : (Dense.cmd (p.code b)).Safe := by
  have e := p.safe b
  rw [List.all_cons,Bool.and_eq_true] at e
  exact Dense.shielded e.1

theorem restored (e : ∀ j< -1, x j=Dense.load (p.codes false) y j) (a : x (-1)=b) :
    LeftEq x (Dense.load (p.codes b) y) := by
  apply Contact.restored (q:=p.code false) (r:=p.code b)
    (y:=Dense.load p.rest y) p.protect (p.valid false) (p.valid b) (p.agree b) e
  rw [a,p.high]

theorem preserve (p : Receiver) (k : Nat) (d : Bool) (e : Pins x n y) :
    Pins (p.make k d x) (20+2*distance k 0+19*(p.codes false).length+n) (p.make k d y) := by
  rw [show 20+2*distance k 0+19*(p.codes false).length+n=
      19+((Rewrite.spacer (distance k 0)).width+(1+(19*(p.codes false).length+n)))
    by simp only [Rewrite.spacer];omega]
  exact source.pins (Routing.Op.preserve (Rewrite.safe_gap _)
    (Rewrite.load.pins d (Dense.pins (p.safe false) e)))

theorem transport (a : Five.Held x (p.make k d y) s) :
    LeftEq ((cell k).face x) (p.pending d y) ∧
    Has ((cell k).face x) 0 (width s) (phase 0 s) :=
  across (n:=k) (r:=0) (y:=p.pending d y) a

theorem pair (l : LeftEq x (p.pending d y)) : x (-1)=false ∧ x (-2)=d :=
  ⟨l (-1) (by decide),l (-2) (by decide)⟩

theorem pin (a : Five.Held x (p.make k d y) s) :
    (cell k).written x (-1)=(d ^^ active s) := by
  obtain ⟨l,u⟩ := transport a
  have e : (cell k).face x 0=active s :=
    (u 0 ((show ∀ r : State, 0<width r by decide) s)).symm.trans (low 0 s)
  change ((cell k).face x (-2) ^^ ((cell k).face x (-1) || (cell k).face x 0))=_
  rw [(pair l).1,(pair l).2,e,Bool.false_or]

private theorem below (l : LeftEq x (p.pending d y)) (j : Int) (hi : j< -1) :
    run x 1 j=Dense.load (p.codes false) y j := by
  have a : Down (fun i => x (i- -2)) (p.pending d y) := by
    intro i lo
    rw [shift,show i+ -2- -2=i by omega]
    exact l i lo
  have e := Rewrite.preserved (d:=d) (y:=Dense.load (p.codes false) y) a j hi
  change run (fun i => x (i- -2)) 1 (j+ -2)=_ at e
  rwa [Recurrent.translate,show j+ -2- -2=j by omega] at e

theorem accept (a : Five.Held x (p.make k d y) s)
    (same : ∀ j : Int, j<↑(size 0 s) → j≠ -1 → z j=(cell k).written x j)
    (bit : z (-1)=b) {ps : Dense.Steps}
    (ok : Five.check t (p.codes b) ps (size 0 s) (upper 0 s)=true) :
    Five.Held (Recurrent.frame z (p.codes b).length) y t := by
  obtain ⟨l,u⟩ := transport a
  have e : LeftEq z (Dense.load (p.codes b) y) := by
    apply restored _ bit
    exact fun j hi => (same j (by omega) (by omega)).trans (below l _ hi)
  have v : Has z 0 (size 0 s) (upper 0 s) := by
    intro i hi
    rw [same _ (by omega) (by omega)]
    exact retained_of_low (pair l).1 u i hi
  exact Five.run_all (s:=t) (qs:=p.codes b) (ps:=ps) (p.safe b) e v ok

theorem spacing (a : Five.Held x (p.make k d y) s) :
    let z := Recurrent.frame x 1
    z (-2-2*(Front.distance k 0:Int))=d ∧
      ∀ j : Int, -2-2*(Front.distance k 0:Int)<j → j<0 → z j=false := by
  let z := Recurrent.frame x 1
  have l : Down (fun j => z (j+2)) ((Rewrite.spacer (Front.distance k 0)).load (p.pending d y)) := by
    intro j hi
    rw [shift,show j+ -2+2=j by omega]
    exact (Front.launch (y:=(Rewrite.spacer (Front.distance k 0)).load (p.pending d y)) a).1 j hi
  have digit := Rewrite.digit (k:=Front.distance k 0) (d:=d)
    (y:=Control.Dense.load (p.codes false) y) l
  have g := Rewrite.gap (k:=Front.distance k 0) (d:=d)
    (y:=Control.Dense.load (p.codes false) y) l
  rw [show (-4:Int)-2*(Front.distance k 0:Int)+2= -2-2*(Front.distance k 0:Int) by omega] at digit
  refine ⟨digit,fun j lo hi => ?_⟩
  have e := g (j-2) (by omega) (by omega)
  rwa [Int.sub_add_cancel] at e

end Receiver
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Front
