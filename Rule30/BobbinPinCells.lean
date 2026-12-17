import Rule30.BobbinPinSimulation

/-! Absolute locations of both gate operands, the newborn output and the receiver contact. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Pin
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open QueueVeto.Frontier.Dual (Loaded strip)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

variable {w : Word} {i j k m n t : Nat} {a b : Bool}

theorem constants :
    openAt=131327 ∧ gate=131328 ∧ trigger=131330 ∧ due=33844133 ∧
    pin=(-9) ∧ base=(-10583613) ∧ width=10583633 ∧
    point openAt pin=10714931 ∧ point openAt (pin+1)=10714932 ∧
    point openAt (pin+2)=10714933 ∧ point gate pin=10714932 ∧
    point (returnDate false) pin=10719540 ∧ point (returnDate true) pin=15306036 ∧
    hub+31=10714930 := by decide +kernel

theorem blank (a b : Bool) (j : Int) (h : 10583633<j) : row a b j=false :=
  clear _ _ _ (by rw [show base=(-10583613) by decide];omega)

theorem justTwo (a b c d : Bool) (j : Int) (l : j≠10714932) (m : j≠10714933) :
    run (row a b) openAt j=run (row c d) openAt j := by
  have f := twoSites a b c d (j-↑openAt+base)
    (by rw [show pin=(-9) by decide,show openAt=131327 by decide,show base=(-10583613) by decide];omega)
    (by rw [show pin=(-9) by decide,show openAt=131327 by decide,show base=(-10583613) by decide];omega)
  rw [←physical,←physical,view,view,show point openAt (j-↑openAt+base)=j by unfold point;omega] at f
  exact f

theorem cells (a b : Bool) :
    let z := row a b
    (∀ j,10583633<j → z j=false) ∧
      run z openAt 10714931=true ∧ run z openAt 10714932=(!a) ∧
      run z openAt 10714933=(!b) ∧
      run z gate 10714932=(a && b) ∧ run z trigger 10714930=(a && b) := by
  have e := (literal a b).2.1
  rw [←physical] at e
  have k := (operands a b).2.2
  have v := (mounted (run (row a b) gate)
    (by rw [physical];exact (assembled _ _).1)).2.trans k
  rw [←run_add] at v
  exact ⟨blank a b,e,(operands a b).1,(operands a b).2.1,k,v⟩

theorem decision (a b : Bool) :
    Watched.alarm.eventually (row a b) ↔ run (row a b) gate 10714932=false := by
  rw [(cells a b).2.2.2.2.1]
  constructor
  · rintro ⟨n,h⟩
    cases e : a && b
    · rfl
    exact False.elim ((ordinary a b).2 e n h)
  exact fun h => ⟨due,((ordinary a b).1 h).1⟩

theorem dates (a b : Bool) (h : (a && b)=false) :
    time a b (stop a b)=if a then 649984 else if b then 20965632 else 5376 := by
  have d := date a b (ending h).1
  rw [(exhaustion h _).mpr (Nat.le_refl _)] at d
  have f : elapsed a b (stop a b)=age (stop a b) []-age 0 (input a b) := by omega
  rw [time,f]
  cases a <;> cases b <;> first | contradiction | decide +kernel

end Rule30.ForwardLoom.Bobbin.Fifo.Pin
