import Rule30.BobbinTritClosed
import Rule30.BobbinTritGateContact
import Rule30.BobbinWeftResult

/-! The same physical family has an accepting X return and terminal
alarm, and a rejecting trajectory with growth and repeated, causally
active Boolean decisions. The guard is a separate finite decision. -/
namespace Rule30.ForwardLoom.Bobbin.Trit.Gate
open HiddenTile.Ivy.Fifo (Word line)
open Weft (Port)
open Rotor.Front.Pair.Compass
set_option Elab.async false
set_option maxRecDepth 12000

variable (f : Word → Bool) (x : Word)

theorem growing (e : f x=false) (a b live : Bool) (n : Nat) :
    n<(line source (Weft.seed (enable f).task x [a,b,live]) (whenAt a b f x live n)).length := by
  have g := widening a b f x e n
  cases live
  · exact g.2.2
  exact Nat.lt_of_lt_of_le g.2.2 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq g.2.1))

theorem afterBudget (e : f x=false) (a b live : Bool) (h : Nat) :
    let c := enable f
    let p := c.task
    let y := [a,b,live]
    let z := Weft.row p x y
    let n := h+Weft.Deadline.budget (Weft.encoding p x.length) (x++y)
    ∃r,let j := whenAt a b f x live (3*r)
       let k := whenAt a b f x live (3*r+1)
       n<Weft.time p x y j ∧ n<(line source (Weft.seed p x y) j).length ∧
       Seen c x y (j+first r) 2 a ∧ Seen c x y (j+second r) 2 b ∧
       Seen c x y (k+third r) 2 (live && nor a b) ∧
       ∀t,¬Watched.alarm.fires (run z t) := by
  let c := enable f
  let n := h+Weft.Deadline.budget (Weft.encoding c.task x.length) (x++[a,b,live])
  let r := n+1
  have l : n<3*r := Nat.le_mul_of_pos_left r (by decide)
  have q := switch a b f x e live r
  exact ⟨r,Nat.lt_trans l (later a b f x e live (3*r)),Nat.lt_trans l (growing f x e a b live (3*r)),
    q.1,q.2.1,q.2.2,Weft.quiet c.task x [a,b,live] e⟩

theorem gateAlarm (a b live : Bool) :
    let c := enable f
    let p := c.task
    let y := [a,b,live]
    let z := Weft.row p x y
    let q := CTS.initial source (Weft.seed p x y)
    Weft.simulation.Rel q z ∧
    (Watched.alarm.eventually z ↔ Halts CTS.next CTS.halted q) ∧
    (Watched.alarm.eventually z ↔ f x=true) ∧
    (f x=true → Weft.seen p x y (Weft.launch p x y+Weft.size p) X ∧
      Weft.seen p x y (Weft.limit p x y) [] ∧
      Weft.time p x y (Weft.limit p x y)<Weft.due p x y ∧
      Watched.Control.First z (Weft.due p x y)) := by
  let p := (enable f).task
  let y := [a,b,live]
  exact ⟨Weft.begins p x y,Weft.sound p x y,Weft.detector p x y,
    fun e => ⟨(Weft.echo p x y e).2.2.1,(Weft.final p x y e).2⟩⟩

end Rule30.ForwardLoom.Bobbin.Trit.Gate
