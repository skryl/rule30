import Rule30.BobbinWeftCause
import Rule30.BobbinWeftSharp

/-! Fixed five appendants and one stationary 01 alarm, with a full
moving parse and independent literal operands. Negative payloads
can keep changing after the finite alarm budget has expired. -/
namespace Rule30.ForwardLoom.Bobbin.Weft
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Fifo.Gear
open Fifo.Gear.Ring (Pair Bank)
open Watched (alarm)
set_option Elab.async false
set_option maxRecDepth 12000

variable (p : Task) (x y : Word)

theorem complete :
    let z := (encoding p x.length).row (x++y)
    let q := CTS.initial source (seed p x y)
    simulation.Rel q z ∧
    (∀ j v,parsed p x y 0 z j v ↔ 0=j ∧ v=seed p x y) ∧
    (alarm.eventually z ↔ Halts CTS.next CTS.halted q) ∧
    (alarm.eventually z ↔ p.accept x=true) ∧
    (p.accept x=true → seen p x y (launch p x y+size p) X ∧
      seen p x y (limit p x y) [] ∧ time p x y (limit p x y)<due p x y ∧
      Watched.Control.First z (due p x y)) ∧
    (p.accept x=false → (∀i,active p x y i) ∧ ∀t,¬alarm.fires (run z t)) := by
  dsimp only
  rw [installed]
  exact ⟨begins _ _ _,initial _ _ _,sound _ _ _,detector _ _ _,
    fun e => ⟨(echo _ _ _ e).2.2.1,(final _ _ _ e).2⟩,
    fun e => ⟨forever _ _ _ e,quiet _ _ _ e⟩⟩

theorem family : Deadline.Installed (row p x y) :=
  ⟨_,_,Nat.le_of_lt (Nat.lt_trans (early p x y) (Copper.GuardTrack.after _)),origin p x y⟩

theorem decidableFromPatch :
    Deadline.answer (encoding p x.length) (x++y)=true ↔
      Halts CTS.next CTS.halted (CTS.initial source (seed p x y)) := by
  have u : Deadline.Installed ((encoding p x.length).row (x++y)) := by
    rw [installed]
    exact family p x y
  exact (Deadline.physical u).trans (complete p x y).2.2.1

theorem injectivePayload (f : Word → Bool) (e : f x=false) (z : Word) (m : y.length=z.length)
    (g : row (identity f y.length) x y=row (identity f y.length) x z) : y=z := by
  apply List.ext_getElem m
  intro i l k
  have a : (data (identity f y.length) x y)[i+1]?=some y[i] := by
    rw [projected,List.getElem?_cons_succ,List.getElem?_eq_getElem l]
  have b : (data (identity f y.length) x z)[i+1]?=some z[i] := by
    rw [m,projected,List.getElem?_cons_succ,List.getElem?_eq_getElem k]
  exact Classical.byContradiction (fun h =>
    distinguishes (identity f y.length) x y z rfl e m a b h g)

theorem lateCarry (c : Port) (e : c.accept x=false) {l r : Bank} {d : Pair}
    (g : c.code x y=Counter.seed (l++d::r)) (h : Nat) :
    ∃ j k a b,
      h+Deadline.budget (encoding c.task x.length) (x++y)<time c.task x y j ∧
      time c.task x y j<time c.task x y k ∧
      Writes c.task x y j b ∧ Writes c.task x y k (a ^^ b) ∧
      ∀t,¬alarm.fires (run (row c.task x y) t) := by
  let n := h+Deadline.budget (encoding c.task x.length) (x++y)
  let w := l++d::r
  have a := increment c x y e g n
  have b := increment c x y e g (n+1)
  exact ⟨lowAt c x y w l n,highAt c x y w l (n+1),(Counter.value d n).1,
    (Counter.value d n).2,a.1,Nat.lt_trans a.2.1 (Nat.lt_trans a.2.2.1 b.2.1),
    a.2.2.2.1,a.2.2.2.2.2.2,quiet c.task x y e⟩

end Rule30.ForwardLoom.Bobbin.Weft
