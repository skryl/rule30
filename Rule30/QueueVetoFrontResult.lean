import Rule30.QueueVetoFrontControl

/-! A single unit-stride sender for each input. The fixed placement
uses the initial source age and length, without locating the head.
The direct placement taps the actual moving head ray. Both reserve
a late observation opportunity on a known two-generation family. -/
namespace Rule30.QueueVeto.Frontier
open Rotor.Front.Pair.Compass hiding bit
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)
open CyclicScan
open Parity (bit odd total)
open Repetition

variable (p : Route) (w : Word) (b : Bool)

theorem summary :
    let n := w.length
    let k := command n
    let a := activation w b
    let t := (p w b).tick
    let x := start p w b
    let c := sender p w b
    c.P=1 ∧ a<t ∧
    (∀ i,Valid w b i → Reads p w b i) ∧
    parse c 3 (c.row a) k (Parity.result (bit w b))=true ∧
    run x a (point p w b a (pin w b))=odd (total (b::w)) ∧
    run x t (origin n)=odd (total (b::w)) ∧
    (Failed (run x) 0 ↔ Halts CTS.next CTS.halted (first (data w b))) ∧
    (bit w b=false → Watched.Control.First x (report p w b)) ∧
    (bit w b=true → ∀ j, ¬Watched.alarm.fires (run x j)) :=
  ⟨rfl,(p w b).afterRead,parsed p w b,(genuine ..).2.1,(liveRead ..).trans (Parity.xor ..),
    (value ..).trans (Parity.xor ..),(heartbeat ..).trans (halting ..).symm,rings p w b,quiet p w b⟩

theorem path :
    let n := w.length
    let x := start fixed w b
    let t := (fixed w b).tick
    (fixed w b).ray= -16*↑(power n) ∧ entry w b+t=15*power n ∧
    ∀ u≤8*power n,
      let s := base w b+u
      run x s (origin n+↑(t-s))=odd (total (b::w)) ∧ Reversed fixed w b s := by
  refine ⟨(blind ..).1,(blind ..).2,?_⟩
  intro u l
  have h : u≤flight w.length := by rw [flight,twice];omega
  exact ⟨(literal w b u h).trans (Parity.xor ..),reverses w b u h⟩

end Rule30.QueueVeto.Frontier
