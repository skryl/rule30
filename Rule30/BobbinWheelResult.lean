import Rule30.BobbinWheelCapacity

/-! Populations of the actual operand banks rotate and the installed
trajectory computes three successive sums in each round. A
separate stationary 01 test detects true exhaustion. -/
namespace Rule30.ForwardLoom.Bobbin.Trit.Wheel
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (phase scan children)
open Weft (Maps Port)
open Alphabet (Mark Page atom enc)
open Tally (Index total marked clean patch)
set_option Elab.async false
set_option maxRecDepth 12000


open Rotor.Front.Pair.Compass

variable (f : Word → Bool) (x : Word) (v : Tape)

theorem physicalAlarm :
    let p := (device f v.length).task
    let y := bits v
    let z := Weft.row p x y
    let q := CTS.initial source (seed f x v)
    Weft.simulation.Rel q z ∧
    (Watched.alarm.eventually z ↔ Halts CTS.next CTS.halted q) ∧
    (Watched.alarm.eventually z ↔ f x=true) ∧
    (f x=true → Weft.seen p x y (Weft.launch p x y+Weft.size p) X ∧
      Weft.seen p x y (Weft.limit p x y) [] ∧
      Weft.time p x y (Weft.limit p x y)<Weft.due p x y ∧
      Watched.Control.First z (Weft.due p x y)) ∧
    (f x=false → ∀t,¬Watched.alarm.fires (run z t)) := by
  let p := (device f v.length).task
  let y := bits v
  exact ⟨Weft.begins p x y,Weft.sound p x y,Weft.detector p x y,
    fun e => ⟨(Weft.echo p x y e).2.2.1,(Weft.final p x y e).2⟩,Weft.quiet p x y⟩

def response (n t : Nat) :=
    observed (device f v.length) x (bits v) (atSweep f x v (n+2)) (n+2)
      v.length (state v n).length t

theorem sumAt (e : f x=false) {n : Nat} (l : 2*v.length≤n/3) :
    response f x v n (mass (state v n)+mass (state v (n+1))) := by
  rw [Nat.add_comm]
  exact (physical f x v e l).2.2.1

theorem running (e : f x=false) (a b c : Nat) {r : Nat} (l : 2*(a+b+c)≤r) :
    let u := preset a b c
    response f x u (3*r) (a+b) ∧
    response f x u (3*r+1) (b+c) ∧
    response f x u (3*r+2) (c+a) := by
  have g := sumAt f x (preset a b c) e (n:=3*r) (by rw [presetSize];omega)
  have h := sumAt f x (preset a b c) e (n:=3*r+1) (by rw [presetSize];omega)
  have k := sumAt f x (preset a b c) e (n:=3*r+2) (by rw [presetSize];omega)
  obtain ⟨s,t,u,w⟩ := across a b c r
  rw [s,t] at g
  rw [t,u] at h
  rw [u,w] at k
  exact ⟨g,h,k⟩

theorem later (e : f x=false) (p : v≠[]) (h : Nat) :
    ∃n,2*v.length≤n/3 ∧ h<Weft.time (device f v.length).task x (bits v) (atSweep f x v n) ∧
      h<(state v n).length := by
  let r := h+2*v.length+1
  have l : 2*v.length≤3*r/3 := by unfold r;omega
  have s : h<atSweep f x v (3*r) := Nat.lt_trans (by unfold r;omega) (startLate _ _ _ _)
  have z : 0<v.length := List.length_pos_iff.mpr p
  have w := Nat.le_mul_of_pos_right r z
  exact ⟨3*r,l,Nat.lt_of_lt_of_le s (Weft.elapsed _ _ _ e _),
    by rw [expands];unfold r at *;omega⟩

theorem beyond (e : f x=false) (p : v≠[]) (h : Nat) :
    let d := v.length
    let c := device f d
    let y := bits v
    let k := h+Weft.Deadline.budget (Weft.encoding c.task x.length) (x++y)
    ∃n,let j := atSweep f x v n
       let u := state v n
       let w := state v (n+1)
       k<Weft.time c.task x y j ∧ k<u.length ∧
       Tally.reads c x y j (positions u) (digits u) ∧
       Tally.reads c x y (atSweep f x v (n+1)) (pins (n+1) d u.length w) (signals d (mass u) w) ∧
       response f x v n (mass w+mass u) ∧ capacity (seed f x v) j n d u := by
  let k := h+Weft.Deadline.budget (Weft.encoding (device f v.length).task x.length) (x++bits v)
  obtain ⟨n,l,t,w⟩ := later f x v e p k
  obtain ⟨a,b,c,g⟩ := physical f x v e l
  exact ⟨n,t,w,a,b,c,ability g⟩

end Rule30.ForwardLoom.Bobbin.Trit.Wheel
