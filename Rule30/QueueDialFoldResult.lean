import Rule30.QueueDialFoldSimulation
import Rule30.QueueDialFoldEdit

/-! One stationary detector for every depth and every finite label.
The unit-stride tap reads parity from the physical row. The source
has repeatedly regenerated its entire tape before the XOR cascade. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Fold
open Compass.Pulse (Word)
open QueueVeto

variable (p : Frontier.Route) (d : Nat) (w : Word) (b : Bool)

theorem parity : result (request d w b)=Parity.odd (Parity.total (b::w)) :=
  (bit d w b).trans (Parity.xor w b)

theorem decision (D : Nat → Nat) (v : Word) :
    let q := select D v
    let x := (encode p (select D)).row v
    (simulation p).Rel (initial q) x ∧
    (Watched.alarm.eventually x ↔ Halts CTS.next CTS.halted (initial q)) ∧
    (Watched.alarm.eventually x ↔ Parity.odd (Parity.total v)=false) := by
  dsimp only
  rw [installed]
  refine ⟨begins _ _,(correct _ _).symm,?_⟩
  rw [←correct,verdict,select,parity]
  cases v <;> rfl

theorem headValue :
    let q := request d w b
    let c := clock p q
    let t := activation q
    let r := Parity.odd (Parity.total (b::w))
    Binary.parse c 3 (c.row t) (k q) (Parity.result r)=true ∧
    run (start p q) t (head p q)=r ∧ run (start p q) (contact p q) (port q)=r := by
  rw [←parity d]
  exact ⟨(genuine ..).1,(genuine ..).2.2,delivery ..⟩

theorem terminates (h : Parity.odd (Parity.total (b::w))=false) :
    let q := request d w b
    CTS.halted (current q (k q+1)) ∧
    strobe q (k q+1)<contact p q ∧ contact p q<report p q ∧
    Watched.Control.First (start p q) (report p q) := by
  have u := (parity d w b).trans h
  exact ⟨drain _ u,afterEmpty p _ u,(later p _).2,firstAlarm p _ u⟩

theorem productive (h : Parity.odd (Parity.total (b::w))=true) :
    let q := request d w b
    (∀i,¬CTS.halted (current q i)) ∧
    (∀t,¬Watched.alarm.fires (run (start p q) t)) := by
  have u := (parity d w b).trans h
  exact ⟨forever _ u,silent p _ u⟩

theorem flight (u : Nat) (l : u≤8*Frontier.power (budget d w.length)) :
    let q := request d w b
    let s := release q+u
    let p := Frontier.fixed
    run (start p q) s (aim p q s)=Parity.odd (Parity.total (b::w)) ∧ reverses p q s := by
  have m : u≤Frontier.flight (label d w).length := by
    rw [Frontier.flight,Frontier.twice,sizeLabel];omega
  rw [←parity d]
  exact path _ (schedule d w b).2.2.1 u m

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Fold
