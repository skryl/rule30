import Rule30.QueueDialFlintPlate

/-! Read just five samples of the same western ray for every command, including the first one. The selection uses the same 24-tick test at both plateaus. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk.Dawn.Flint
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
set_option maxRecDepth 5200
set_option maxHeartbeats 240000
set_option Elab.async false
open Gong (release)
open DoubleRelay.Bobbin.Track hiding frame
local notation "B" => Penta.Path.begin
local notation "T" => Penta.Path.trace
open Glide (block delay doubled grows early late same next hop)
open Gauge (laps measured push grow)

local notation "site" => Penta.Path.site

def pins (v : Nat → Bool) : Nat :=
  16*(v 0).toNat+8*(v 2).toNat+4*(v 17).toNat+2*(v 21).toNat+(v 23).toNat
def keyAt (v : Nat → Bool) := [1,30,7,24,5,26,6,25,9,22].contains (pins v)
def port (x : Row) (t : Nat) := keyAt (fun j => single x (t+j))

theorem calibrated (a : Bool) (i : Fin 12) (b : Bool) : keyAt (wire a i b)=a :=
  (by decide +kernel : ∀d:Bool,∀j:Fin 12,∀z:Bool,keyAt (wire d j z)=d) a i b

theorem five (x : Row) (t : Nat) (a : Bool) (i : Fin 12) (b : Bool)
    (h : ∀j≤23,single x (t+j)=wire a i b j) : port x t=a := by
  rw [←calibrated a i b]
  simp only [port,keyAt,pins,h 0 (by decide),h 2 (by decide),h 17 (by decide),
    h 21 (by decide),h 23 (by decide)]

variable (p : CTS.Program) (w : Word) (n d : Nat) (e b : Bool) (v : Word)
  (g : mask w=false) (y : flow p w n=b::v) (l : first w n≤d) (r : d≤target w n)
include g y l r

theorem short (u : Nat) (hu : u≤23) :
    let t := atTime p w n d e
    let x := seed p w
    single x (t+u) = wire (activeAt w n d e b) (phase (-↑d)) (single x t) u := by
  have h := Dawn.far w n
  intro t x
  induction u with
  | zero => rw [Nat.add_zero,init]
  | succ u ih =>
    have f : site (t+(u+1))=site (t+u)+1 := by
      unfold t
      rw [ray p w n d e (by omega) _ (by omega),ray p w n d e (by omega) _ (by omega)]
      omega
    have s := sender p w n d e b v g y l r u (by omega)
    rw [advance,←ih (by omega),←s.1,←s.2,single,f,show site (t+u)+1-1=site (t+u) by omega,
      ←Nat.add_assoc,run,Rule30.step]
    rfl

theorem read : port (seed p w) (atTime p w n d e)=activeAt w n d e b :=
  five _ _ _ _ _ (short p w n d e b v g y l r)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk.Dawn.Flint
