import Rule30.TrackSpoolQuotientDelaySelect

/-!
Physical use of the ordered output. In a single ordinary Rule 30 orbit
the bits of generated, padded appendant data select the next operation.
A one-cell causal check changes the chosen branch while preserving both
of its operands. All positions in the main statement are physical.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Order
open HiddenTile (Strip)
open HiddenTile.Relay (put)
open Ruler (frame)

def field (v : Code) := Digits.install (fun _ => false) 0 (age v)
def board (p : CTS.Program) (i : Fin p.size) (w : Word) :=
  let v := data p i w
  signal (field v) 0 v
def clock (p : CTS.Program) (i : Fin p.size) (w : Word) :=
  age (data p i w)+3060*pending p i w

theorem outside (p : CTS.Program) (i : Fin p.size) (w : Word) :
    (∀r,r< -12 → board p i w r=false) ∧
    ∀r,top 0 (data p i w)+2521≤r → board p i w r=false := by
  refine ⟨?_,right _ _ _⟩
  intro r l
  rw [board,left _ _ _ _ (by omega),field,Digits.install,if_neg (by omega)]

theorem layer (p : CTS.Program) (i : Fin p.size) (w : Word) :
    let t := clock p i w
    Strip (run (board p i w) (t+8)) (↑(t+8:Nat)-12) 16 (Select.inner (pending p i w)) := by
  let t := clock p i w
  let v := data p i w
  have h := Select.ready (arrives (field v) 0 p i w) (left _ _ _)
  change Strip (frame (board p i w) (t+8)) (0-12) 16 _ at h
  intro _ s l
  have q := h s l
  rw [frame,show (0:Int)-12+↑s+↑(t+8:Nat)=↑(t+8:Nat)-12+↑s by omega] at q
  exact q

theorem decision (p : CTS.Program) (i : Fin p.size) (w : Word) :
    let t := clock p i w
    let d := pending p i w
    let x := board p i w
    let y := run x (t+8)
    let j := (t:Int)
    y (j-1)=d.testBit 2 ∧ y j=d.testBit 1 ∧ y (j+2)=(!d.testBit 0) ∧
    run x (t+13) (j+3)=Select.choose (!y (j+2)) (y j) (y (j-1)) ∧
    run x (t+15) (j+3)=Select.tandem d ∧
    ∀e : Bool,run (put y (j-1) e) 5 (j+3)=Select.choose (!y (j+2)) (y j) e := by
  let t := clock p i w
  have h := Select.gate (j:=↑(t+8:Nat)) (layer p i w)
  rw [show ↑(t+8:Nat)-(9:Int)=↑t-1 by omega,show ↑(t+8:Nat)-(8:Int)=↑t by omega,
      show ↑(t+8:Nat)-(6:Int)=↑t+2 by omega] at h
  simp only [frame,←run_add,
    show ↑(t+8:Nat)-(10:Int)+↑(5:Nat)=↑t+3 by omega,
    show ↑(t+8:Nat)-(12:Int)+↑(7:Nat)=↑t+3 by omega] at h
  exact h

theorem four (p : CTS.Program) (i : Fin p.size) (w : Word) :
    let t := clock p i w
    let d := pending p i w
    let y := run (board p i w) t
    y (↑t-6)=d.testBit 0 ∧ y (↑t-8)=d.testBit 1 ∧
    y (↑t-9)=d.testBit 2 ∧ y (↑t-12)=d.testBit 3 := by
  let v := data p i w
  have h := Digits.raw (Digits.read (arrives (field v) 0 p i w) (left _ _ _))
  simp only [frame,Int.zero_sub,Int.add_comm (-_)] at h
  exact h

end Rule30.TrackSpool.Quotient.Delay.Order
