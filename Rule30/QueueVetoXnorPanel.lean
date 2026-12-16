import Rule30.QueueVetoXnorSource

/-! Vane's ordinary sampling aperture computes both complementary
bits. Positions 278 and 279 carry equality and inequality. -/
namespace Rule30.QueueVeto.Xnor
open Rule30.DoubleRelay.Bobbin
open Rule30.DoubleRelay.Bobbin.Track
open HiddenTile.Ivy.Fifo (Word)
open TrackChime
open TrackChime.Vane (P length)
open Weave (Machine)
set_option Elab.async false
set_option maxRecDepth 3500
set_option maxHeartbeats 1600000
open TagRelay TagRelay.Apex
open HiddenTile.Holly.Home.Sixteen (Ready code span)
open Packet (Has agree)
open Plan.Packed (join)

def panel := join 1 29 (code 5) 93290743660
def digits (a b : Bool) := 5 ||| (a.toNat <<< 975) ||| (b.toNat <<< 3303)
def patch (a b : Bool) := join 1 63 panel (digits a b)
def Flight (x : Row) (a b : Bool) := Has x 0 14013 (patch a b)
def answer (a b : Bool) := if a=b then 22 else 26

variable {x y : Row} {a b : Bool}

theorem register (g : Flight x a b) :
    Has x 0 (HiddenTile.Holly.Home.Sixteen.span 5) (code 5) := by
  apply g.replace (by decide)
  cases a <;> cases b <;> decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 150000000 in
theorem certified : ∀a b,agree 5 (Vane.probe (patch a b)) (answer a b)=true := by
  intro u v
  cases u <;> cases v <;> decide +kernel

theorem arrival (g : Ready x (Octet.issue y) 5) (h : Flight x a b) :
    Has (Octet.port x) 0 5 (answer a b) :=
  (Vane.atProbe g h).replace (by decide) (certified a b)

theorem bits (g : Ready x (Octet.issue y) 5) (h : Flight x a b) :
    run x 13732 278=decide (a=b) ∧ run x 13732 279=decide (a≠b) ∧ run x 13732 280=true := by
  have c := arrival g h
  change Octet.port x (0+↑(2:Nat))=_ ∧ Octet.port x (0+↑(3:Nat))=_ ∧
      Octet.port x (0+↑(4:Nat))=_
  rw [←c 2 (by decide),←c 3 (by decide),←c 4 (by decide)]
  cases a <;> cases b <;> decide

theorem sample (g : Ready x (Octet.issue y) 5) (h : Flight x a b) :
    Octet.sample x=decide (a=b) := by
  change Eye.logic (run x 13732 278) (run x 13732 279) (run x 13732 280)=_
  obtain ⟨i,j,k⟩ := bits g h
  rw [i,j,k]
  cases a <;> cases b <;> decide

end Rule30.QueueVeto.Xnor
