import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderLoopLoomQuadCrossTurn

/-!
A synchronized 240-tick implementation of any function on two bits.
All finite-table entries refer to controls, never to the current state.
Each entry packs a 28/14/64/28/14/64/28-tick sequence.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad.Cross
open Commands (Op)
open Carrier (ray)
open Packet (Has)
open Plan.Packed (join)
set_option maxRecDepth 8200
set_option maxHeartbeats 3200000

abbrev Map4 := Reg → Reg

def key (f : Map4) :=
  value (f ⟨false,false⟩) + 4*value (f ⟨true,false⟩) +
  16*value (f ⟨false,true⟩) + 64*value (f ⟨true,true⟩)

def plans : List Nat := [
  0x0000000, 0x26284a1, 0x21284a1, 0x40284a1, 0x262bead, 0x2489ac0, 0x3c892c0, 0x26eb6ad,
  0x09ab6ad, 0x3c8dec0, 0x41c92c0, 0x3d8dec0, 0x402bead, 0x26ab6ad, 0x3d892c0, 0x36abead,
  0x2628489, 0x242be24, 0x3fab624, 0x2d8f224, 0x2689aad, 0x24226ad, 0x3cab6c0, 0x3e8dead,
  0x3c8bead, 0x3cb02ad, 0x2f8f2c0, 0x40f02ad, 0x26eb6c0, 0x3dab62f, 0x3dab6c0, 0x2d8bec0,
  0x2128489, 0x3fab637, 0x0cab624, 0x37ab637, 0x3c8f2ad, 0x3ceb6ad, 0x24ab63c, 0x40ab6ad,
  0x39892ad, 0x2f892ad, 0x0c626ad, 0x40892ad, 0x3d8f2ad, 0x2fab6ad, 0x2dab63c, 0x37abead,
  0x4028489, 0x3e8f224, 0x37ab624, 0x362be24, 0x26ab6c0, 0x3e8bec0, 0x40eb6c0, 0x26ab62f,
  0x3d8bead, 0x3db02ad, 0x408f2c0, 0x37b03ad, 0x3d89aad, 0x2d8dead, 0x37ebec0, 0x36226ad,
  0x26226ad, 0x2489aad, 0x3c8dead, 0x3eab6c0, 0x262be24, 0x2428489, 0x2f8f224, 0x3dab624,
  0x3fab62f, 0x24eb6c0, 0x2f8bec0, 0x3fab6c0, 0x3eb02ad, 0x3e8bead, 0x40b03ad, 0x2d8f2c0,
  0x2689ac0, 0x242bead, 0x24eb6ad, 0x3e892c0, 0x24284a1, 0x0200000, 0x24684a1, 0x23284a1,
  0x24ab6ad, 0x246bead, 0x34abead, 0x3f892c0, 0x3e8dec0, 0x0bab6ad, 0x3f8dec0, 0x3b89ac0,
  0x3c8bec0, 0x24ab6c0, 0x24ab62f, 0x40ebec0, 0x3c8f224, 0x2468489, 0x342be24, 0x35ab624,
  0x2f8dead, 0x3f89aad, 0x34226ad, 0x35ebec0, 0x3fb02ad, 0x3f8bead, 0x35b03ad, 0x35afac0,
  0x3eeb6ad, 0x3e8f2ad, 0x40abead, 0x26ab63c, 0x3dab637, 0x2328489, 0x35ab637, 0x0eab624,
  0x2dab6ad, 0x3f8f2ad, 0x35abead, 0x2fab63c, 0x2d892ad, 0x3b892ad, 0x35a9aad, 0x0e626ad,
  0x21226ad, 0x3c892ad, 0x41c92ad, 0x3d892ad, 0x3fab63c, 0x3cab6ad, 0x2f8f2ad, 0x3dab6ad,
  0x09ab624, 0x24ab637, 0x0c68489, 0x2dab637, 0x37ab63c, 0x40eb6ad, 0x408f2ad, 0x37ebead,
  0x3c8f2c0, 0x3cf02ad, 0x2f8bead, 0x2fb02ad, 0x3ceb6c0, 0x24626ad, 0x2f89aad, 0x3f8dead,
  0x24ab624, 0x246be24, 0x3428489, 0x35afa24, 0x40ab6c0, 0x35ab62f, 0x35ab6c0, 0x35afbc0,
  0x39892c0, 0x2f8dec0, 0x0cab6ad, 0x408dec0, 0x2f892c0, 0x34ab6ad, 0x342bead, 0x35ab6ad,
  0x0c684a1, 0x34284a1, 0x0400000, 0x35284a1, 0x40892c0, 0x35eb6ad, 0x352bead, 0x3789ac0,
  0x3d8f2c0, 0x40b02ad, 0x408bead, 0x37f03ad, 0x2fab6c0, 0x3f8bec0, 0x35eb6c0, 0x2fab62f,
  0x2dab624, 0x3f8f224, 0x3528489, 0x372be24, 0x37abec0, 0x35a9bad, 0x3589aad, 0x37226ad,
  0x40226ad, 0x3eeb6c0, 0x3d8dead, 0x2d89aad, 0x3ef02ad, 0x3e8f2c0, 0x2db02ad, 0x2d8bead,
  0x37ab62f, 0x40abec0, 0x408bec0, 0x37ab6c0, 0x402be24, 0x26ab624, 0x408f224, 0x3628489,
  0x3eab6ad, 0x3dab63c, 0x3fab6ad, 0x2d8f2ad, 0x3e892ad, 0x23226ad, 0x3f892ad, 0x3b89aad,
  0x40ebead, 0x35ab63c, 0x35ebead, 0x35afaad, 0x26ab637, 0x0bab624, 0x2fab637, 0x0e68489,
  0x3d8bec0, 0x2dab6c0, 0x2dab62f, 0x37eb6c0, 0x40f03ad, 0x3f8f2c0, 0x35f03ad, 0x35afbad,
  0x408dead, 0x35abec0, 0x35226ad, 0x3789aad, 0x3d8f224, 0x2fab624, 0x352be24, 0x3728489,
  0x36ab6ad, 0x2d892c0, 0x37ab6ad, 0x362bead, 0x2d8dec0, 0x3b892c0, 0x35a9bc0, 0x0eab6ad,
  0x37eb6ad, 0x35a9ac0, 0x3589ac0, 0x372bead, 0x36284a1, 0x0e684a1, 0x37284a1, 0x0600000]

def lookup (n : Nat) := plans[n]?.getD 0
def operation (k : Nat) (r : Reg) : Reg :=
  let a := change (k%128) r
  let b := rotate (action (cmd (k/128%8)) a)
  let c := change (k/1024%128) b
  let d := rotate (action (cmd (k/131072%8)) c)
  change (k/1048576) d

def design (k : Nat) (p : Stream) :=
  Quad.route (k%128) (input (cmd (k/128%8)) (turn
    (Quad.route (k/1024%128) (input (cmd (k/131072%8)) (turn
      (Quad.route (k/1048576) p))))))

def instruction (f : Map4) := design (lookup (key f))

private theorem bound (r : Reg) : value r<4 := by
  cases r with | mk l h => cases l <;> cases h <;> decide

private theorem table (n : Fin 256) :
    key (operation (lookup n.val))=n.val := by
  revert n
  decide +kernel

theorem unique (f g : Map4) (e : key f=key g) : f=g := by
  have i {r s : Reg} (h : value r=value s) : r=s := by
    obtain ⟨a,b⟩ := r
    obtain ⟨c,d⟩ := s
    revert h
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  have r := bound (f ⟨false,false⟩)
  have s := bound (f ⟨true,false⟩)
  have t := bound (f ⟨false,true⟩)
  have u := bound (f ⟨true,true⟩)
  have v := bound (g ⟨false,false⟩)
  have w := bound (g ⟨true,false⟩)
  have x := bound (g ⟨false,true⟩)
  have y := bound (g ⟨true,true⟩)
  unfold key at e
  funext a
  obtain ⟨l,h⟩ := a
  cases l <;> cases h <;> apply i <;> omega

theorem exactPlan (f : Map4) : operation (lookup (key f))=f := by
  have a : key f<256 := by
    have r := bound (f ⟨false,false⟩)
    have s := bound (f ⟨true,false⟩)
    have t := bound (f ⟨false,true⟩)
    have u := bound (f ⟨true,true⟩)
    unfold key
    omega
  exact unique _ _ (table ⟨key f,a⟩)

variable {x : Row} {t : Nat} {j : Int} {p : Stream} {r : Reg} {f : Map4}

theorem perform (h : Slot x t j (instruction f p) r) :
    Slot x (t+240) (j+116) p (f r) := by
  have a := (cycle h.route.next)
  have b := (cycle a.route.next).route
  rw [show t+240=t+28+14+64+28+14+64+28 by omega,
    show j+116=j+12+6+34+12+6+34+12 by omega]
  rw [←congrFun (exactPlan f) r]
  exact b

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad.Cross
