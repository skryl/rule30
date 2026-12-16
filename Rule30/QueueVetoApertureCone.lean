import Rule30.QueueVetoAperture

/-! Two short eastern preparations that realize both earlier apertures
on the actual western control of a fresh request. -/
namespace Rule30.QueueVeto.Aperture
open TagRelay TagRelay.Apex
open TrackChime
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready span code)
open HiddenTile.Fir (view)
open Packet (Has agree evolve)
open Plan.Packed (join)
open Ruler (frame)
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000
set_option Elab.async false

def seed (b : Bool) := (584:Nat) ||| (if b then 2^86 else 0)
def packet (b : Bool) := join 1 27 key (join 1 29 (code 5) (seed b))
def moving (b : Bool) := evolve (join 1 1280 0 (evolve (packet b) 22)) 640
def base := 0x19bc297ad2a3ab9a9c6cf165d0
def wave := join 1 12085 (Center.Masks.repeatBlock 101 base 7) TagRelay.Apex.patch
def travel (b : Bool) := evolve (join 1 12149 wave (moving b)) 13060

set_option maxRecDepth 40000 in
set_option maxHeartbeats 50000000 in
theorem certified : ∀ b : Bool,agree 19 (travel b) (prefixBits b)=true := by decide +kernel

end Rule30.QueueVeto.Aperture
