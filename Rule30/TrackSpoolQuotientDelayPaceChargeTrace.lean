import Rule30.TrackSpoolQuotientDelayPaceChargeBoard

/-!
The written flag has a direct local representation as well as the
new delay. It is the bit immediately before the common packet on
the same ray. The next tail bit appears on the preceding ray.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Pace.Charge
open HiddenTile (Strip)
open HiddenFollow.Phase (eff)
open LampStop.Octave.Half (parity)
open LampStop.Octave.Half.Band (Pair)
open Ruler (frame)

variable {x : Row} {j : Int} {q : Nat} {b : Bool}

theorem Out.before (h : Out x j q b) :
    frame x (wait b-1) j=b := by
  obtain ⟨d,g,f⟩ := (h.1.1 (wait b-1) (by cases b <;> decide)).small
  have e := g 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at e
  exact e.trans ((by decide : ∀d : Fin 4,∀v : Bool,
    eff d.val=edge (wait v-1) → d.val.testBit 0=v) d b f)

def Trace (x : Row) (j : Int) (r : Nat) (d e : Bool) :=
  frame x (r-1) j=d ∧ Strip (frame x r) j 8 62 ∧ Read (frame x r) j e

theorem Out.trace (h : Out x j q b) : Trace x j (wait b) b (parity q) :=
  ⟨h.before,h.1.2,h.read⟩

theorem trace (x : Row) (j : Int) {v : Code} (h : Halve.value v=b.toNat+32*q) :
    Trace (board x j v) (port j) (date (age v) q b) b (parity q) := by
  have e := (prepared x j h).1.go.trace
  rw [Trace] at e ⊢
  rw [←lag,show atTime (age v) q+wait b-1=atTime (age v) q+(wait b-1) by
    have g : 0<wait b := by cases b <;> decide
    omega,Ruler.add,Ruler.add]
  exact e

theorem pulses (x : Row) (j : Int) {v : Code} (h : Halve.value v=b.toNat+32*q) :
    let y := board x j v
    let k := port j
    let r := date (age v) q b
    run y (r-1) (k+↑r-1)=b ∧ run y (r+1) (k+↑r)=parity q ∧
    run y (r+2) (k+↑r+1)=(!parity q) := by
  obtain ⟨a,_,_,d,g,_⟩ := trace x j h
  dsimp only
  let r := date (age v) q b
  have e : 1≤r := by unfold r date;omega
  change frame _ (r-1) _=_ at a
  change frame (frame _ r) 1 _=_ at d
  change frame (frame _ r) 2 _=_ at g
  rw [frame,show port j+↑(r-1:Nat)=port j+↑r-1 by omega] at a
  rw [←Ruler.add,frame,show port j-1+↑(r+1:Nat)=port j+↑r by omega] at d
  rw [←Ruler.add,frame,show port j-1+↑(r+2:Nat)=port j+↑r+1 by omega] at g
  exact ⟨a,d,g⟩

end Rule30.TrackSpool.Quotient.Delay.Pace.Charge
