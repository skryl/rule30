import Rule30.CopperTrillWire

/-! A raw bit is assembled at site 2 in every round. Independently toggling that site at any of the three returns reverses the subsequent lamp signal. -/
namespace Rule30.Copper.Trill
open DoubleRelay.Bobbin
open MovingReel
open CyclicScan hiding first
open HiddenTile.Ivy.Fifo (Word)
open Carillon (Stream Token)
open Ruler (frame)
open Carillon.Token
open Coda (Layout Wheel spin trit runAt Schedule)


set_option Elab.async false

variable {u : Pins} {n k : Nat} {x : Row} {b : Bool}

theorem Here.launch (h : Here u n k 3 x b) :
    MovingReel.watch x 1103 ↔ b=false := by
  have z : ((datum (Carillon.pair (active b))).advance
      (Coda.program (script u n) (start n k+3))).a=true ↔ b=false := by
    rw [Coda.program,gateAt _ _ _ _ (by decide),Carillon.translated]
    rw [show change u 3=true from rfl]
    cases b <;> decide
  constructor
  · intro g
    exact z.mp (Carillon.consecutive h 0 g)
  intro g
  exact MovingReel.lamp.confirmed ((Station.ready h).emitted (z.mpr g))

theorem Here.output (h : Here u n k 3 x b) : x 2=(!b) := by
  rw [(Register.cells h.2).2.2]
  cases b <;> rfl

theorem edited (u : Pins) (n k : Nat) (e : Row) (i : Nat) (a : 1≤i) (l : i≤3) :
    Here u n k 3 (run (Carillon.flip (line u n k e i)) (period*(3-i))) (even u) := by
  have z := (states u n k e i l).invert
  have w : ∀a b c : Bool,
      (((!a) ^^ b) ^^ c)=even ⟨a,b,c⟩ ∧
      ((!(a ^^ b)) ^^ c)=even ⟨a,b,c⟩ := by decide
  obtain rfl|rfl|rfl : i=1 ∨ i=2 ∨ i=3 := by omega
  · have d := (z.next (by decide)).next (by decide)
    rw [←run_add,show period+period=period*(3-1) by decide] at d
    rw [←(w u.a u.b u.c).1]
    exact d
  · have d := z.next (by decide)
    rw [←(w u.a u.b u.c).2]
    exact d
  change Here _ _ _ _ _ (!(!even u)) at z
  rwa [Bool.not_not] at z

theorem causal (u : Pins) (n k : Nat) (e : Row) :
    let y := line u n k e 3
    y 2=even u ∧ (MovingReel.watch y 1103 ↔ even u=true) ∧
    ∀i,1≤i → i≤3 →
      let z := run (Carillon.flip (line u n k e i)) (period*(3-i))
      z 2=(!even u) ∧ (MovingReel.watch z 1103 ↔ even u=false) := by
  have d := states u n k e 3 (by decide)
  change Here _ _ _ _ _ (!even u) at d
  exact ⟨d.output.trans (Bool.not_not _),d.launch.trans (Iff.of_eq (Bool.not_eq_false' _)),
    fun i a l => ⟨(edited u n k e i a l).output,(edited u n k e i a l).launch⟩⟩

theorem family (h : Nat) (u : Pins) (x : Stream) (n : Nat) :
    let q := mount h (spread h u x) n
    Coda.Concurrent q ∧
    ((∃t,report q.row t) ↔ ∃j,Track.Latch.Alarm q.pin j) ∧
    (∀t,report q.row t ↔ ∃j,Track.Latch.Alarm q.pin (begin h+j) ∧ t=offset n+period*j) ∧
    (∀t,report q.row t ↔ even u=true ∧ ∃i,t=offset n+cycle*i) :=
  let g := valid h u x
  ⟨shared g n,faithful g n,compares g n,all g n⟩

end Rule30.Copper.Trill
