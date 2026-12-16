import Rule30.WatchHeadCanalPollRoute
import Rule30.ForwardLoomBraidBell110BobbinRead

namespace Rule30.ForwardLoom.Bobbin.Stripe
open Rule30.HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet (Has)

/-! The raw data spacing is 746, plus one cell after each group of five.
Only a high bit differs from the period-533 reference. -/
abbrev Slot := Fin 5

def slot (j : Nat) : Slot := ⟨j%5,by omega⟩
def pos (j : Nat) : Int := 143+746*↑j+↑(j/5)
def index (r : Slot) : Nat := [3,20,39,57,75][r.val]!
def offset (r : Slot) : Nat := [20,69,36,44,52][r.val]!
def localTime (r : Slot) : Nat := [122,282,236,135,285][r.val]!
def phase (r : Slot) : Nat := [8,4,11,6,1][r.val]!
def distance (j : Nat) := 91*(j/5)+index (slot j)
def station (j : Nat) : Int := 41*↑(distance j)
def base : Row := Poll.sea 0 11

def raw (r : Slot) : Nat := [
  0xfcadef734703d2108eb4c22f9ce94bb3b07397bc4e4c4e784379fb79c67287048735cf64c7e4ea38,
  0x9620f4ba18f9b88bc5968746ec367964b51329c79fcadef734703d2108eb4c22f9ce94bb3b07397b,
  0x9d839cbde2726273c21bcfdbce3394382439ae7b263f2751c4fda0fcad37825883d2e863e6e22f16,
  0x1d1bb0d9e592d44ca71e7f2b7bdcd1c0f48423ad308be73a52ecec1ce5ef1393139e10de7ede719c,
  0xc121cd73d931f93a8e27ed07e569bc12c41e97431f371178b2d0e8dd86cf2c96a26538f3f95bdee6][r.val]!
def raised (r : Slot) := raw r ^^^ (1<<<(offset r-1))

theorem geometry : ∀r : Slot, 41*index r+offset r=143+746*r.val ∧
    index r≤91 ∧ 1≤offset r ∧ offset r≤70 ∧ (11+(91-index r))%13=phase r%13 ∧
    localTime r≤285 ∧ (raw r).testBit (offset r-1)=false := by decide +kernel

set_option maxRecDepth 9000
set_option maxHeartbeats 40000000

theorem stock : ∀r : Slot,∀i : Fin 320,
    (raw r).testBit i.val=ground (phase r) (532-i.val) := by decide +kernel

theorem response : ∀r : Slot,
    inspect (if r=3 then sends else sleeps) (localTime r) (phase r) (raised r)=true := by
  decide +kernel

end Rule30.ForwardLoom.Bobbin.Stripe
