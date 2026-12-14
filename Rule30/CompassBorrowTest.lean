import Rule30.CompassBorrowGate

/-!
One-cell comparisons after the zero test and after the write.
Ordinary operation does not need these comparisons.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Borrow
open Ruler
open Switch (Strip)
open Four (sweep)

private theorem change {x : Row} {v : Nat} {j : Int} (a : Strip x j v) (k : Nat) :
    Strip (Switch.flip x (j+k)) j (v ^^^ (2^k:Nat)) := by
  intro i
  rw [Switch.flip,Nat.testBit_xor,Nat.testBit_two_pow,a]
  by_cases h : i=k
  · subst i
    simp
  simp [h,Ne.symm h,show j+↑i≠j+↑k by omega]

def edited (u : Port) := (sweep 1 u.code 47) ^^^ 4
def used (u : Port) (b : Bool) := (sweep 1 (u.ext b) 48) ^^^ 2

set_option maxRecDepth 3000 in
private theorem changed (u : Port) :
    (sweep 1 (edited u) 1).testBit 0=(!u.next.p) ∧
    (sweep 1 (edited u) 17).testBit 0=(!u.next.p) ∧
    (sweep 1 (edited u) 17).testBit 3=u.next.d ∧
    (sweep 1 (edited u) 17).testBit 4=u.next.c := by
  revert u
  apply Port.all
  decide +kernel

set_option maxRecDepth 3000 in
private theorem carried (u : Port) : ∀ b,
    (sweep 1 (used u b) 39).testBit 0=(!(sweep 1 (u.ext b) 87).testBit 0) := by
  revert u
  apply Port.all
  decide +kernel

variable {x : Row} {u : Port}

theorem Live.test (h : Live x u) :
    let y := Switch.flip (frame x 47) 24
    frame y 1 22=(!frame x 48 22) ∧ frame y 17 22=(!frame x 64 22) ∧
    frame y 17 25=frame x 64 25 ∧ frame y 17 26=frame x 64 26 := by
  have a : Strip (Switch.flip (frame x 47) 24) 22 (edited u) := change (Strip.after h 47) 2
  obtain ⟨p,q,r,s⟩ := changed u
  obtain ⟨c,d,_,_,b⟩ := h.next.initial
  dsimp only
  rw [h.write,b,d,c]
  exact ⟨(a.after 1 0).trans p,(a.after 17 0).trans q,
    (a.after 17 3).trans r,(a.after 17 4).trans s⟩

theorem Live.transmit (h : Live x u) :
    let y := Switch.flip (frame x 48) 22
    frame y 39 21=(!frame x 87 21) := by
  have a : Strip (Switch.flip (frame x 48) 22) 21 (used u (x 21)) := change (h.extend.after 48) 1
  have p : frame x 87 21=(sweep 1 (u.ext (x 21)) 87).testBit 0 := h.extend.after 87 0
  rw [p]
  exact (a.after 39 0).trans (carried ..)

/-- Comparing only the just-written parity bit. Its difference remains
on the same moving ray at every tick and all higher rays stay identical. -/
theorem written (x : Row) (t : Nat) :
    Rightmost (frame (Switch.flip (frame x 48) 22) t) (frame x (48+t)) 22 := by
  rw [add]
  apply front
  constructor
  · simp [Switch.flip]
  intro i hi
  rw [Switch.flip,if_neg (by omega)]

theorem downstream (x : Row) (n : Nat) :
    let y := Switch.flip (frame x 48) 22
    let t := 16+64*n
    frame y t 22≠frame x (64*(n+1)) 22 ∧
    frame y (t+47) 22≠frame x (64*(n+1)+47) 22 ∧
    frame y (t+47) 24=frame x (64*(n+1)+47) 24 ∧
    frame y (t+48) 22≠frame x (64*(n+1)+48) 22 := by
  dsimp only
  rw [show 64*(n+1)+47=48+(16+64*n+47) by omega,
    show 64*(n+1)+48=48+(16+64*n+48) by omega,
    show 64*(n+1)=48+(16+64*n) by omega]
  exact ⟨(written ..).1,(written ..).1,(written ..).2 _ (by decide),(written ..).1⟩

end Rule30.Rotor.Front.Pair.Compass.Borrow
