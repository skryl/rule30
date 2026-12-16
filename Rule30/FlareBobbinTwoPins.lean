import Rule30.FlareBobbinTwoLayout

/-! The 155 boards have independent physical readouts for both positions and the write pointer. Each builds a fresh Flare entrance by tick 29. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Two

open ForwardLoom.Bobbin.Fifo (Digit Tape scan turns drains)
open Pulse (Word)
set_option Elab.async false
variable {s : Memory} {n t i : Nat}

open Fast (Clock Top)
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

private theorem pointer : ∀ q : Digit,∀ j : Item,∀ p : Digit,
    (fuel q j).testBit (origin p)=decide (p=q) := by decide +kernel

private theorem literal : ∀ q : Digit,∀ j : Item,∀ b : Bool,∀ r : Digit,
    (fuel q j).testBit (pin q b r)=decide ((data j)[b.toNat]?=some r) := by decide +kernel

private theorem reverse : ∀ j k : Item,
    (data j)[0]?=(data k)[0]? → (data j)[1]?=(data k)[1]? → j=k := by decide +kernel

variable (n : Nat) (q : Digit) (j : Item)

theorem position (p : Digit) :
    board n q j (site n+↑(origin p))=true ↔ p=q := by
  rw [top n q j,pointer,decide_eq_true_eq]

theorem pins (b : Bool) (r : Digit) :
    board n q j (site n+↑(pin q b r))=true ↔ (data j)[b.toNat]?=some r := by
  rw [top n q j,literal,decide_eq_true_eq]

theorem different (p : Digit) (k : Item) (h : board n q j=board n p k) : q=p ∧ j=k := by
  have e := (position n q j q).mpr rfl
  rw [h,position] at e
  subst p
  have same (b : Bool) : (data j)[b.toNat]?=(data k)[b.toNat]? := by
    have eq (r : Digit) : (data j)[b.toNat]?=some r ↔ (data k)[b.toNat]?=some r := by
      rw [←pins n q j b r,←pins n q k b r,h]
    cases a : (data j)[b.toNat]? with
    | some r => exact ((eq r).mp a).symm
    | none =>
      cases z : (data k)[b.toNat]? with
      | none => rfl
      | some r => have v := (eq r).mpr z;rw [v] at a;contradiction
  exact ⟨rfl,reverse j k (same false) (same true)⟩

def upper := run (board n q j) 29

def high := Rounds.walk (Rounds.cycle (Rounds.cycle (fuel q j))) 7>>>13

theorem rest : Port.Rest (upper n q j) (site (n+1)) := (socket n q j).build

private theorem moved : ∀ q : Digit,∀ j : Item,
    Rounds.waits (fun z => (Rounds.walk z 7>>>13)==high q j) 2 (fuel q j)=true := by
  decide +kernel

theorem highTop : Top (upper n q j) (site (n+1)) (high q j) := by
  obtain ⟨z,g,p,w,_⟩ := Rounds.through (socket n q j).rest.ready.armed (top n q j) (moved q j)
  have v := (Rounds.path p w (show 7≤11 by decide)).higher 13
  rw [←run_add,show site n+↑(13:Nat)=site (n+1) by unfold site;omega,beq_iff_eq.mp g] at v
  exact v

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Two
